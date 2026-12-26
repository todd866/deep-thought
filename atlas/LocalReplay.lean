import BlankDensity

/-! Finite preparation followed by a reversible reader. A fault at a
fixed offset can recur whenever the preparation and reader state recur.
The fault may test any bounded local window starting at that offset. -/
namespace DeepThought.LocalReplay
open MeasureTheory Finset BlankDensity
open scoped Classical
noncomputable section

variable {X M : Type} (F : X → X) (U : X → Equiv.Perm M) (b : M)
  (seed : Set X) (bad : Set (X × M)) (k : ℕ)

def starts : Set X :=
  {x | x ∈ seed ∧ (step F U)^[k] (x,b) ∈ bad}

def errors (x : X) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, if (step F U)^[k+i] (x,b) ∈ bad then (1 : ℝ) else 0

theorem replay (x : X) (n : ℕ) :
    visits F U b (starts F U b seed bad k) (x,b) n ≤ errors F U b bad k x n := by
  unfold visits errors
  apply sum_le_sum
  intro i _
  rw [Function.iterate_add_apply]
  generalize (step F U)^[i] (x,b) = z
  rcases z with ⟨y,m⟩
  by_cases h : y ∈ starts F U b seed bad k ∧ m = b
  · obtain ⟨⟨s,d⟩,rfl⟩ := h
    simp [mark,starts,s,d]
  · simp only [mark,ite_eq_right h]
    split <;> simp

theorem finite_errors {x : X} {N : ℕ}
    (settles : ∀ t ≥ N, (step F U)^[t] (x,b) ∉ bad) (n : ℕ) :
    errors F U b bad k x n ≤ N := by
  unfold errors
  calc
    _ ≤ ∑ i ∈ range n, (if i ∈ range N then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro i _
      by_cases h : i < N
      · rw [ite_eq_left (mem_range.mpr h)]
        split <;> simp
      · rw [ite_eq_right (settles (k+i) (by omega)),ite_eq_right (mt mem_range.mp h)]
    _ ≤ ∑ i ∈ range N, (1 : ℝ) := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg
        (fun i hi => (mem_filter.mp hi).2) (fun _ _ _ => by norm_num)
    _ = _ := by simp

variable [Fintype M] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {q : ℝ}

theorem frequent (hq : 0 < q) (pres : MeasurePreserving F μ μ)
    (large : Fintype.card M * q < μ.real (starts F U b seed bad k))
    (meas : ∀ H, MeasurableSet (sparse F U b (starts F U b seed bad k) q H))
    (integ : ∀ H, Integrable (total F U b (starts F U b seed bad k) q H) μ) :
    ∃ x ∈ starts F U b seed bad k, ∀ n : ℕ, n*q ≤ errors F U b bad k x n := by
  by_contra! h
  have a := anytime F U b (starts F U b seed bad k) q hq.le pres meas integ
  apply (not_le_of_gt large)
  apply le_trans _ a
  refine measureReal_mono ?_
  intro x hx
  obtain ⟨n,l⟩ := h x hx
  exact ⟨hx,n,lt_of_le_of_lt (replay F U b seed bad k x n) l⟩

theorem no_warmup (hq : 0 < q) (pres : MeasurePreserving F μ μ)
    (large : Fintype.card M * q < μ.real (starts F U b seed bad k))
    (meas : ∀ H, MeasurableSet (sparse F U b (starts F U b seed bad k) q H))
    (integ : ∀ H, Integrable (total F U b (starts F U b seed bad k) q H) μ) :
    ¬ ∀ x ∈ seed, ∃ N : ℕ, ∀ t ≥ N, (step F U)^[t] (x,b) ∉ bad := by
  intro h
  obtain ⟨x,hx,l⟩ := frequent F U b seed bad k hq pres large meas integ
  obtain ⟨N,y⟩ := h x hx.1
  obtain ⟨n,hn⟩ := exists_nat_gt ((N : ℝ) / q)
  exact (not_le_of_gt ((div_lt_iff₀ hq).mp hn))
    ((l n).trans (finite_errors F U b bad k y n))

end
end DeepThought.LocalReplay
