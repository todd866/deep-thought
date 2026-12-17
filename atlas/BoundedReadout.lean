import SpeedMoments

namespace DeepThought.BoundedReadout
open Finset Real
noncomputable section

/-- x and y are speeds normalised by the cap. -/
theorem squareLoss {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2 * (y-x)^2 ≤ (y^2-x^2)^2 := by
  have e := mul_nonneg (sq_nonneg (y-x)) (show 0 ≤ y^2 + 2*x*y by positivity)
  linarith

/-- The variance of the squared-speed grid controls speed error. -/
theorem gridRisk {n : ℕ} (w y : Fin n → ℝ) (x r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hy : ∀ i, 0 ≤ y i) (hx : 0 < x)
    (h : ∑ i, w i * (y i ^ 2 - x^2)^2 ≤ x^2 * r) :
    ∑ i, w i * (y i - x)^2 ≤ r := by
  apply le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) h
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (squareLoss hx.le (hy i)) (hw i)

/-- Clipping gains exactly the mass needed for renormalisation in the L1 budget. -/
theorem clippedMass {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∑ i, a i = 1) (p : ∀ i, 0 ≤ b i) :
    1 ≤ ∑ i, max (a i) 0 ∧
    ((∑ i, max (a i) 0) - 1) + ∑ i, |max (a i) 0 - b i| ≤
      (∑ i, |a i - b i|) := by
  constructor
  · rw [← ha]
    exact sum_le_sum fun i _ => le_max_left _ _
  · have e : ∑ i, (max (a i) 0 - a i + |max (a i) 0 - b i|) ≤
        ∑ i, |a i - b i| := by
      apply sum_le_sum
      intro i _
      rcases le_total 0 (a i) with h | h
      · simp [max_eq_left h]
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr (p i)),
          abs_of_nonpos (sub_nonpos.mpr (h.trans (p i)))]
        linarith
    rw [sum_add_distrib, sum_sub_distrib, ha] at e
    exact e

end
end DeepThought.BoundedReadout
