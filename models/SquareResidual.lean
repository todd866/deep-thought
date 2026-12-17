import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative isolated score changes for two balanced groups. -/
namespace DeepThought.SquareResidual

theorem balanced (a b r : ℝ) (ha : 1 ≤ a) (hb : a ≤ b) (diff : b ≤ a+1)
    (small : r^2 ≤ 1) :
    r^2+a*(a-1)+b*(b-1) ≤ 2*a*b := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr diff)]

theorem dot_margin {a b r D L : ℝ} (pos : 0 < D) (len : 0 < L)
    (small : r^2 ≤ 1/64) (size : D ≤ 2*a*b) (norm : L ≤ 1+r^2) :
    (64/65)*r^2 ≤ 2*r^2*a*b/(D*L) := by
  have hd : D*L ≤ (2*a*b)*(65/64) :=
    mul_le_mul size (by linarith) len.le (pos.le.trans size)
  apply (le_div_iff₀ (mul_pos pos len)).mpr
  have h := mul_le_mul_of_nonneg_left hd (sq_nonneg r)
  linarith

theorem payoff_margin {r d c g u s : ℝ} (hr : 0 < r)
    (margin : (64/65)*r^2 ≤ d) (cosine : 7/4 ≤ c)
    (pay : 0 ≤ g) (roots : u ≤ 3) (hs : 0 ≤ s) (sine : s ≤ 6*r)
    (identity : d*c = 8*g*u*s) :
    r/96 ≤ g := by
  have lower := mul_le_mul margin cosine (by norm_num)
    (by nlinarith : 0 ≤ d)
  have upper := mul_le_mul_of_nonneg_left
    (mul_le_mul roots sine hs (by norm_num)) pay
  by_contra! h
  have strict := mul_lt_mul_of_pos_left h hr
  linarith [sq_nonneg r]

end DeepThought.SquareResidual
