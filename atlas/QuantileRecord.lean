import HarmonicInverse

namespace DeepThought.QuantileRecord
open Finset
noncomputable section

/-- d is the grid spacing, r the range of a leaf of probability h. -/
theorem leaf (h r d : ℝ) (ph : 0 ≤ h) (pr : 0 ≤ r) (stop : h*r ≤ d^2) :
    h*((r+d)/2)^2 ≤ d^2/2*(r+h) := by
  linarith [mul_nonneg ph (sq_nonneg (r-d)), mul_le_mul_of_nonneg_right stop pr]

theorem distortion {n : ℕ} (h r : Fin n → ℝ) (d : ℝ)
    (ph : ∀ i, 0 ≤ h i) (pr : ∀ i, 0 ≤ r i)
    (stop : ∀ i, h i*r i ≤ d^2)
    (mass : ∑ i, h i = 1) (variation : ∑ i, r i ≤ 1) :
    ∑ i, h i*((r i+d)/2)^2 ≤ d^2 := by
  refine (sum_le_sum (fun i _ => leaf _ _ _ (ph i) (pr i) (stop i))).trans ?_
  rw [← mul_sum, sum_add_distrib, mass]
  linarith [mul_le_mul_of_nonneg_left variation (sq_nonneg d)]

theorem level {n : ℕ} (r : Fin n → ℝ) (h d : ℝ) (ph : 0 ≤ h)
    (split : ∀ i, d^2 ≤ h*r i) (variation : ∑ i, r i ≤ 1) :
    (n:ℝ)*d^2 ≤ h := by
  have e := sum_le_sum (s := univ) (fun i _ => split i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at e
  exact e.trans (mul_le_of_le_one_right ph variation)

theorem bitBudget (leaves grid increments : ℕ) (size : leaves ≤ 3*grid)
    (ordered : increments ≤ grid) :
    (2*leaves-1) + leaves + increments ≤ 10*grid := by omega

/-- Equal records can only cover a Hamming ball of radius M/4
when each decoded law is within 1/(8M) of its source. -/
theorem collision (m gap dist e : ℝ) (p : 0 < m) (g : 0 ≤ dist)
    (geometry : gap = 4*m^3*dist^2) (triangle : dist ≤ 2*e)
    (accuracy : 8*m*e ≤ 1) : gap ≤ m/4 := by
  have a : m*dist ≤ 1/4 := by
    linarith [mul_le_mul_of_nonneg_left triangle p.le]
  have b : (m*dist)^2 ≤ (1/4:ℝ)^2 :=
    pow_le_pow_left₀ (mul_nonneg p.le g) a 2
  linarith [mul_le_mul_of_nonneg_left b p.le]

end
end DeepThought.QuantileRecord
