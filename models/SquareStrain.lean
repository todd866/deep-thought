import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Scalar budget for a selected Gram entry and the remaining entries. -/
namespace DeepThought.SquareStrain

theorem obstruction {d q target noise mass rest hit : ℝ}
    (hd : 0 < d) (ht : 0 < target)
    (hn : noise ≤ 216*q*target) (nonneg : 0 ≤ noise)
    (hm : mass ≤ 25*d) (hr : rest ≤ noise*mass)
    (negative : hit ≤ -target) (psd : 0 ≤ hit+rest) :
    1 ≤ 5400*q*d := by
  have h := mul_le_mul_of_nonneg_left hm nonneg
  have k := mul_le_mul_of_nonneg_right hn (show 0 ≤ 25*d by linarith)
  apply le_of_mul_le_mul_right _ ht
  linarith

theorem residual_change {x y a b p q m : ℝ}
    (old : |x*y| ≤ 2*m^2) (new : |a*b| ≤ 3*m^2)
    (move₁ : |p| ≤ 3*m^2) (move₂ : |q| ≤ 3*m^2) :
    |a*b - x*y + p + q| ≤ 11*m^2 := by
  obtain ⟨c,d⟩ := abs_le.mp old
  obtain ⟨e,f⟩ := abs_le.mp new
  obtain ⟨g,h⟩ := abs_le.mp move₁
  obtain ⟨i,j⟩ := abs_le.mp move₂
  apply abs_le.mpr
  constructor <;> linarith

theorem rescale {x y a b m : ℝ} (lower : 1 ≤ a+b)
    (sq : a^2-b^2 = y^2-x^2)
    (hx : x^2 ≤ 3*m^2) (hy : y^2 ≤ 3*m^2) :
    |a-b| ≤ 3*m^2 := by
  apply abs_le.mpr
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ b-a by nlinarith) (sub_nonneg.mpr lower)]
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ a-b by nlinarith) (sub_nonneg.mpr lower)]

end DeepThought.SquareStrain
