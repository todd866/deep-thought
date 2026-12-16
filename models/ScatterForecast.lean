import ScatterReach
import ScatterRadius

/-! Exact support of the next sample given a finite assembly history
and a known total squared amplitude. The vector support is a ball in the
conserved-mean hyperplane. Its coordinate projections are narrower than
those of a ball with the same radius in the ambient space. -/
namespace DeepThought.ScatterForecast
open ScatterGate ScatterHistory ScatterLine ScatterWindow ScatterReach
noncomputable section
variable {ι : Type} [Fintype ι]

def centre (v : Line ι) (N : ℕ) : Vec ι :=
  fun i => avg (v N) + (3/5)*err (v N) i

def radiusSq (v : Line ι) (N : ℕ) (E : ℝ) := (16/25)*(E - price v N)

def projected (v : Line ι) (N : ℕ) (E : ℝ) :=
  radiusSq v N E * (((Fintype.card ι : ℝ) - 1) / Fintype.card ι)

def Next (v : Line ι) (N : ℕ) (E : ℝ) (w : Vec ι) : Prop :=
  ∃ s : State ι, FiniteEnergy s ∧ total s = E ∧
    (∀ k ≤ N, (step^[k] s).1 = v k) ∧ (step^[N+1] s).1 = w

private def extend (v : Line ι) (N : ℕ) (w : Vec ι) : Line ι :=
  fun k => if k = N+1 then w else v k

omit [Fintype ι] in
private theorem prior (v : Line ι) (N : ℕ) (w : Vec ι) {k : ℕ} (hk : k ≤ N) :
    extend v N w k = v k := ite_eq_right (by omega)

private theorem unchanged (v : Line ι) (N : ℕ) (w : Vec ι) :
    price (extend v N w) N = price v N := by
  rw [price, price, prior v N w (Nat.zero_le _)]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have h := Finset.mem_range.mp hk
  have eq : input (extend v N w) k = input v k := by
    funext i
    rw [input, prior v N w h, prior v N w h.le]
    rfl
  rw [eq]

variable [Nonempty ι]

theorem centred (v : Line ι) (N : ℕ) : avg (centre v N) = avg (v N) := by
  have eq : centre v N = visible (v N) 0 := by
    funext i
    simp [centre, visible, err, avg]
  rw [eq, avg_visible]

theorem vector_iff (v : Line ι) (N : ℕ) (E : ℝ) (w : Vec ι)
    (hm : ∀ k ≤ N, avg (v k) = avg (v 0)) :
    Next v N E w ↔ avg w = avg (v 0) ∧ ScatterGate.sq (w - centre v N) ≤ radiusSq v N E := by
  have next : extend v N w (N+1) = w := by simp [extend]
  have equiv : Next v N E w ↔ Feasible (extend v N w) (N+1) E := by
    constructor
    · rintro ⟨s, h, e, past, last⟩
      refine ⟨s, h, e, fun k hk => ?_⟩
      by_cases ht : k = N+1
      · rw [ht, next, last]
      · rw [prior v N w (by omega), past k (by omega)]
    · rintro ⟨s, h, e, all⟩
      exact ⟨s, h, e, fun k hk => (all k (by omega)).trans (prior v N w hk),
        (all _ le_rfl).trans next⟩
  have m (k : ℕ) (hk : k ≤ N) : avg (extend v N w k) = avg (extend v N w 0) := by
    rw [prior v N w hk, prior v N w (Nat.zero_le _), hm k hk]
  rw [equiv, next_iff _ _ _ m, next, prior v N w (Nat.zero_le _), unchanged]
  apply and_congr_right
  intro hw
  have hsq : ScatterGate.sq (input (extend v N w) N) = (25/16)*ScatterGate.sq (w - centre v N) := by
    unfold ScatterGate.sq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [input, next, prior v N w le_rfl, Pi.sub_apply, centre, err, hw, hm N le_rfl]
    ring
  rw [hsq, radiusSq]
  constructor <;> intro h <;> linarith

theorem coordinate_iff (v : Line ι) (N : ℕ) (E : ℝ)
    (h : Feasible v N E) (i : ι) (x : ℝ) :
    (∃ w, Next v N E w ∧ w i = x) ↔ (x - centre v N i)^2 ≤ projected v N E := by
  obtain ⟨hm, he⟩ := (feasible_iff v N E).mp h
  have hr : 0 ≤ radiusSq v N E := mul_nonneg (by norm_num) (sub_nonneg.mpr he)
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [projected, ← mul_div_assoc, le_div_iff₀ hc, mul_comm _ (Fintype.card ι : ℝ),
    mul_comm (radiusSq _ _ _), ← ScatterRadius.feasible i _ hr]
  constructor
  · rintro ⟨w, hw, eq⟩
    obtain ⟨h₁, h₂⟩ := (vector_iff _ _ _ _ hm).mp hw
    refine ⟨w - centre v N, ?_, h₂, by rw [Pi.sub_apply, eq]⟩
    rw [sub_eq_add_neg, avg_add, avg_neg, h₁, centred, hm N le_rfl, add_neg_cancel]
  · rintro ⟨u, hu, e, hi⟩
    refine ⟨u + centre v N, (vector_iff _ _ _ _ hm).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [avg_add, hu, zero_add, centred, hm N le_rfl]
    · rwa [add_sub_cancel_right]
    · rw [Pi.add_apply, hi, sub_add_cancel]

end
end DeepThought.ScatterForecast
