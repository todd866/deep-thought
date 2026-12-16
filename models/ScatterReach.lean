import ScatterWindow

/-! An exact initial budget and a prescribed assembly window. Surplus
squared amplitude fits in a single constant outgoing cell. Its mean is
invisible to the assembly in both directions of time. -/
namespace DeepThought.ScatterReach
open ScatterGate ScatterLine ScatterHistory ScatterWindow
noncomputable section

variable {ι : Type} [Fintype ι]

def Feasible (v : Line ι) (N : ℕ) (E : ℝ) : Prop :=
  ∃ s : State ι, FiniteEnergy s ∧ total s = E ∧ ∀ n ≤ N, (step^[n] s).1 = v n

def surplus (ι : Type) [Fintype ι] (r : ℝ) : Line ι :=
  fun k _ => if k = 0 then Real.sqrt (r / Fintype.card ι) else 0

def padded (v : Line ι) (N : ℕ) (E : ℝ) : State ι :=
  (v 0, prefixInput v N, surplus ι (E - price v N))

theorem price_succ (v : Line ι) (N : ℕ) :
    price v (N+1) = price v N + ScatterGate.sq (input v N) := by
  rw [price, Finset.sum_range_succ, price, add_assoc]

variable [Nonempty ι]

private theorem spare {r : ℝ} (hr : 0 ≤ r) :
    finiteLine (surplus ι r) ∧ stored (surplus ι r) = r := by
  have h : HasSum (fun k => ScatterGate.sq (surplus ι r k))
      (∑ k ∈ ({0} : Finset ℕ), ScatterGate.sq (surplus ι r k)) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp only [Finset.mem_singleton] at hk
    simp [surplus, hk, ScatterGate.sq]
  refine ⟨h.summable, h.tsum_eq.trans ?_⟩
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  simp only [Finset.sum_singleton, ScatterGate.sq, surplus, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Real.sq_sqrt (div_nonneg hr hc.le), mul_div_cancel₀ _ hc.ne']

theorem padded_same (v : Line ι) (N : ℕ) (E : ℝ) :
    ScatterSplit.Same (padded v N E) (witness v N) := by
  apply (ScatterFibre.both_iff _ _).mpr
  refine ⟨rfl, fun _ => rfl, fun k => ?_⟩
  funext i
  change err (surplus ι (E - price v N) k) i = err (0 : Vec ι) i
  unfold surplus
  rw [err, ScatterConsensus.constant_avg, sub_self]
  simp [err, avg]

/-- Every budget at least the minimum is attained exactly. The proposed
trace need not satisfy any constraints beyond the observed window. -/
theorem feasible_iff (v : Line ι) (N : ℕ) (E : ℝ) :
    Feasible v N E ↔ (∀ n ≤ N, avg (v n) = avg (v 0)) ∧ price v N ≤ E := by
  constructor
  · rintro ⟨s, hs, rfl, h⟩
    exact ⟨((window_iff s v N).mp h).2.1, lower_bound hs h⟩
  · rintro ⟨hm, hE⟩
    obtain ⟨hs, hv, he⟩ := attain v N hm
    obtain ⟨ho, heo⟩ := spare (ι := ι) (sub_nonneg.mpr hE)
    refine ⟨padded v N E, ⟨hs.1, ho⟩, ?_, fun n hn => ((padded_same v N E).1 n).trans (hv n hn)⟩
    have hz : stored (0 : Line ι) = 0 := by simp [stored, ScatterGate.sq]
    simp only [total, witness, hz, add_zero] at he
    simp only [total, padded, he, heo, add_sub_cancel]

/-- The extra sample must have the conserved mean. Its additional cost
is the squared amplitude of the incoming deviation it determines. -/
theorem next_iff (v : Line ι) (N : ℕ) (E : ℝ) (hm : ∀ n ≤ N, avg (v n) = avg (v 0)) :
    Feasible v (N+1) E ↔ avg (v (N+1)) = avg (v 0) ∧
      price v N + ScatterGate.sq (input v N) ≤ E := by
  rw [feasible_iff, price_succ]
  constructor
  · exact fun h => ⟨h.1 _ le_rfl, h.2⟩
  · rintro ⟨next, cost⟩
    refine ⟨fun n hn => ?_, cost⟩
    rcases Nat.eq_or_lt_of_le hn with rfl | lt
    · exact next
    · exact hm n (by omega)

theorem continuation_iff (v : Line ι) (N : ℕ) (E : ℝ)
    (hm : ∀ n ≤ N+1, avg (v n) = avg (v 0)) :
    Feasible v (N+1) E ↔ price v N + ScatterGate.sq (input v N) ≤ E := by
  rw [feasible_iff, price_succ, and_iff_right hm]

end
end DeepThought.ScatterReach
