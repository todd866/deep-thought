import ScatterSplit

/-! Reading the assembly from tick 0 through N determines the centred
parts of exactly N incoming cells. The price below includes the initial
assembly. No conditions are imposed on the intended history after N. -/
namespace DeepThought.ScatterWindow
open ScatterGate ScatterLine ScatterHistory Finset
noncomputable section

variable {ι : Type} [Fintype ι]

def price (v : Line ι) (N : ℕ) : ℝ :=
  ScatterGate.sq (v 0) + ∑ k ∈ range N, ScatterGate.sq (input v k)

def prefixInput (v : Line ι) (N : ℕ) : Line ι :=
  fun k => if k < N then input v k else 0

def witness (v : Line ι) (N : ℕ) : State ι := (v 0, prefixInput v N, 0)

variable [Nonempty ι]

/-- A compatible run needs exactly the initial assembly, the conserved
mean on this window and the specified incoming deviations before N. -/
theorem window_iff (s : State ι) (v : Line ι) (N : ℕ) :
    (∀ n ≤ N, (step^[n] s).1 = v n) ↔
    s.1 = v 0 ∧ (∀ n ≤ N, avg (v n) = avg (v 0)) ∧
      ∀ k < N, err (s.2.1 k) = input v k := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_le N), ?_, ?_⟩
    · intro n hn
      rw [← h n hn, ← h 0 (Nat.zero_le N), mean]
      rfl
    · intro k hk
      rw [← forced s k]
      funext i
      simp only [input, h (k+1) hk, h k hk.le]
  · rintro ⟨init, hm, cells⟩ n hn
    induction n with
    | zero => exact init
    | succ n ih =>
      rw [Function.iterate_succ_apply', step, head, zero_add, ih (by omega)]
      change visible (v n) (s.2.1 n) = v (n+1)
      funext i
      rw [visible, cells n hn, input]
      unfold err
      rw [hm (n+1) hn, hm n (by omega)]
      ring

/-- The output line, common modes and unread inputs cannot lower the cost. -/
theorem lower_bound {s : State ι} {v : Line ι} {N : ℕ} (hs : FiniteEnergy s)
    (h : ∀ n ≤ N, (step^[n] s).1 = v n) : price v N ≤ total s := by
  obtain ⟨init, _, cells⟩ := (window_iff s v N).mp h
  have hi : (∑ k ∈ range N, ScatterGate.sq (input v k)) ≤ stored (ScatterSplit.centre s.2.1) := by
    rw [sum_congr (s₂ := range N) (g := fun k => ScatterGate.sq (err (s.2.1 k)))
      rfl (fun k hk => by rw [cells k (mem_range.mp hk)])]
    exact Summable.sum_le_tsum _ (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (centered hs.1)
  have ho : 0 ≤ stored (ScatterSplit.centre s.2.2) :=
    tsum_nonneg (fun _ => sum_nonneg (fun _ _ => sq_nonneg _))
  apply le_trans _ (ScatterSplit.least (s := s) hs ⟨fun _ => rfl, fun _ => rfl⟩)
  change _ ≤ ScatterGate.sq s.1 + stored (ScatterSplit.centre s.2.1) +
    stored (ScatterSplit.centre s.2.2)
  rw [price, init]
  exact (add_le_add le_rfl hi).trans (le_add_of_nonneg_right ho)

/-- Set every unforced degree of freedom to zero. The construction also
works at N = 0 with no incoming cells used. -/
theorem attain (v : Line ι) (N : ℕ) (hm : ∀ n ≤ N, avg (v n) = avg (v 0)) :
    FiniteEnergy (witness v N) ∧
      (∀ n ≤ N, (step^[n] (witness v N)).1 = v n) ∧ total (witness v N) = price v N := by
  have hi : HasSum (fun k => ScatterGate.sq (prefixInput v N k))
      (∑ k ∈ range N, ScatterGate.sq (input v k)) := by
    have eq : (∑ k ∈ range N, ScatterGate.sq (input v k)) =
        ∑ k ∈ range N, ScatterGate.sq (prefixInput v N k) := by
      exact sum_congr rfl fun k hk => by simp [prefixInput, mem_range.mp hk]
    rw [eq]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    rw [mem_range] at hk
    simp [prefixInput, hk, ScatterGate.sq]
  refine ⟨⟨hi.summable, by simp [witness, finiteLine, ScatterGate.sq]⟩,
    (window_iff _ _ _).mpr ⟨rfl, hm, ?_⟩, ?_⟩
  · intro k hk
    funext i
    simp [witness, prefixInput, hk, err, input_mean]
  · have ei : stored (prefixInput v N) = _ := hi.tsum_eq
    have eo : stored (0 : Line ι) = 0 := by simp [stored, ScatterGate.sq]
    simp [witness, total, price, ei, eo]

theorem minimum (v : Line ι) (N : ℕ) (hm : ∀ n ≤ N, avg (v n) = avg (v 0)) :
    IsLeast {E : ℝ | ∃ s : State ι, FiniteEnergy s ∧
      (∀ n ≤ N, (step^[n] s).1 = v n) ∧ total s = E} (price v N) := by
  refine ⟨⟨witness v N, attain v N hm⟩, ?_⟩
  rintro _ ⟨s, hs, h, rfl⟩
  exact lower_bound hs h

end
end DeepThought.ScatterWindow
