import LockBudget
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A bound even for changing, cross-coupled corrections. The conclusion
concerns confinement of every phase in a fixed lifted interval.
Recovering a word from some other part of a moving trajectory is a
different task. -/
namespace DeepThought.LockSharing
open Set Real
noncomputable section

variable {d : ℕ} {K ε : ℝ} {x : Fin d → ℝ → ℝ}

/-- The permitted disturbance pushes every coordinate at +ε.
The correction can adapt in time and may depend on the whole system. -/
def Pushed (x : Fin d → ℝ → ℝ) (K ε : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ u : Fin d → ℝ, (∑ i, |u i|) ≤ K ∧
    ∀ i, HasDerivAt (x i) (ε + u i) t

def total (x : Fin d → ℝ → ℝ) (t : ℝ) := ∑ i, x i t

theorem speed (law : Pushed x K ε) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableAt ℝ (total x) t ∧ (d:ℝ)*ε - K ≤ deriv (total x) t := by
  obtain ⟨u,hu,h⟩ := law t ht
  have step : HasDerivAt (total x) (∑ i, (ε + u i)) t :=
    HasDerivAt.fun_sum (fun i _ => h i)
  refine ⟨step.differentiableAt,?_⟩
  rw [step.deriv,Finset.sum_add_distrib]
  have lower := Finset.sum_le_sum (s := Finset.univ) (fun i _ => neg_le_abs (u i))
  rw [Finset.sum_neg_distrib] at lower
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

theorem drift (law : Pushed x K ε) {T : ℝ} (ht : 0 ≤ T) :
    ((d:ℝ)*ε - K)*T ≤ total x T - total x 0 := by
  have cont : ContinuousOn (total x) (Ici 0) :=
    fun _ h => (speed law h).1.continuousAt.continuousWithinAt
  have diff : DifferentiableOn ℝ (total x) (interior (Ici 0)) :=
    fun _ h => (speed law (interior_subset h)).1.differentiableWithinAt
  simpa using (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv cont diff
    (fun _ h => (speed law (interior_subset h)).2) 0 (mem_Ici.mpr le_rfl) T (mem_Ici.mpr ht) ht

theorem necessary (law : Pushed x K ε) {B : ℝ}
    (bounded : ∀ t : ℝ, 0 ≤ t → total x t ≤ B) : (d:ℝ)*ε ≤ K := by
  by_contra! small
  have gap := sub_pos.mpr small
  let t := (B - total x 0 + 1)/((d:ℝ)*ε-K)
  have ht : 0 < t := div_pos (by linarith [bounded 0 le_rfl]) gap
  have h := drift law ht.le
  rw [show ((d:ℝ)*ε-K)*t = B - total x 0 + 1 from mul_div_cancel₀ _ gap.ne'] at h
  linarith [bounded t ht.le]

/-- Under a simultaneous worst-case constant push, a bounded solution
exists precisely at the same threshold as the independent memory bank.
At equality each component can cancel its own disturbance. -/
theorem threshold (d : ℕ) (K : ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    (∃ x : Fin d → ℝ → ℝ, Pushed x K ε ∧ ∃ B, ∀ t, 0 ≤ t → total x t ≤ B) ↔ (d:ℝ)*ε ≤ K := by
  constructor
  · rintro ⟨_,law,_,bound⟩
    exact necessary law bound
  · intro enough
    refine ⟨fun _ _ => 0,fun t _ => ⟨fun _ => -ε,?_,fun i => ?_⟩,0,by simp [total]⟩
    · simpa [abs_of_nonneg he] using enough
    · simpa using hasDerivAt_const t (0 : ℝ)

end
end DeepThought.LockSharing
