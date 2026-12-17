import Mathlib.Analysis.InnerProductSpace.Orthonormal

noncomputable section
namespace DeepThought.ObserverReducing
open scoped RealInnerProductSpace
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Different blocks may use different witness states, observation times and sensors.
theorem quietBlock {n : ℕ} {T J : Type*} [Fintype J]
    (V : Fin n → Submodule ℝ E)
    (orth : ∀ i k, i ≠ k → ∀ x ∈ V i, ∀ y ∈ V k, ⟪x,y⟫ = 0)
    (U : T → E → E) (preserve : ∀ t x, ‖U t x‖ = ‖x‖)
    (stable : ∀ i t x, x ∈ V i → U t x ∈ V i)
    (sensor : J → E) (δ : ℝ) (hd : 0 < δ)
    (budget : ∑ j, ‖sensor j‖^2 < (n:ℝ)*δ^2) :
    ∃ i, ∀ x ∈ V i, ‖x‖ = 1 → ∀ t j, |⟪U t x,sensor j⟫| < δ := by
  classical
  by_contra! h
  choose x hx norm t j hits using h
  let v := fun i => U (t i) (x i)
  have hv : Orthonormal ℝ v := by
    refine ⟨fun i => (preserve _ _).trans (norm i), ?_⟩
    intro i k ne
    exact orth i k ne _ (stable i _ _ (hx i)) _ (stable k _ _ (hx k))
  have lower (i : Fin n) : δ^2 ≤ ∑ a, ‖⟪v i,sensor a⟫‖^2 := by
    apply le_trans _ (single_le_sum (f := fun a => ‖⟪v i,sensor a⟫‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ (j i)))
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ hd.le (hits i) 2
  have bound (a : J) : ∑ i, ‖⟪v i,sensor a⟫‖^2 ≤ ‖sensor a‖^2 :=
    hv.sum_inner_products_le (sensor a)
  have total := sum_le_sum (s := univ) (fun i _ => lower i)
  rw [sum_comm (f := fun i a => ‖⟪v i,sensor a⟫‖^2)] at total
  have b := total.trans (sum_le_sum (fun a _ => bound a))
  exact budget.not_ge (by simpa using b)

-- Reflection in the hyperplane normal to a unit vector.
def reflect (u x : E) := x - (2*⟪x,u⟫) • u

theorem reversible (u x : E) (h : ‖u‖ = 1) :
    reflect u (reflect u x) = x ∧ ‖reflect u x‖ = ‖x‖ := by
  have a : ⟪reflect u x,u⟫ = -⟪x,u⟫ := by
    rw [reflect,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,h]
    ring
  constructor
  · rw [reflect, a, reflect, mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
  · have e : ‖reflect u x‖^2 = ‖x‖^2 := by
      rw [reflect,norm_sub_sq_real,real_inner_smul_right,norm_smul,
        Real.norm_eq_abs,h,mul_one,sq_abs]
      ring
    nlinarith [norm_nonneg x, norm_nonneg (reflect u x)]

-- A dense sensor orbit suffices, with arbitrary bounded errors at each reading.
theorem eventual {T : Type*} (orbit : T → E) (x : E)
    (hx : ‖x‖ = 1) (dense : ∀ ε : ℝ, 0 < ε → ∃ t, ‖orbit t - x‖ < ε)
    (δ : ℝ) (hδ : δ < 1/2) (y : T → ℝ)
    (noise : ∀ t, |y t - ⟪orbit t,x⟫| ≤ δ) : ∃ t, δ < y t := by
  obtain ⟨t,ht⟩ := dense (1-2*δ) (by linarith)
  have a := real_inner_le_norm (x-orbit t) x
  rw [inner_sub_left,real_inner_self_eq_norm_sq,hx,norm_sub_rev] at a
  exact ⟨t,by linarith [abs_le.mp (noise t)]⟩

end DeepThought.ObserverReducing
