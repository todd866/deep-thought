import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Recovery of line distances from a noisy farthest point. -/
namespace DeepThought.SquareEndpoint

theorem one_side {x y p e : ℝ} (hx : p-e ≤ x) (hy : p-e ≤ y)
    (he : 0 ≤ e) :
    |(|x-p| - |y-p|) - (x-y)| ≤ 2*e := by
  have aux (a : ℝ) (ha : p-e ≤ a) : |a-p| ≤ a-p+2*e := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact abs_le.mpr ⟨by linarith [le_abs_self (x-p), aux y hy],
    by linarith [le_abs_self (y-p), aux x hx]⟩

theorem endpoint {x y p o e : ℝ} (hx : |x-o| ≤ |p-o| + 2*e)
    (hy : |y-o| ≤ |p-o| + 2*e) (he : 0 ≤ e) :
    |(|x-p| - |y-p|) - (x-y)| ≤ 4*e ∨
    |(|x-p| - |y-p|) - (y-x)| ≤ 4*e := by
  rcases le_total p o with h|h
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hx hy
    have r := one_side (p := p) (x := x) (y := y) (e := 2*e)
      (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hy).1]) (by linarith)
    linarith
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hx hy
    have r := one_side (p := -p) (x := -x) (y := -y) (e := 2*e)
      (by linarith [(abs_le.mp hx).2]) (by linarith [(abs_le.mp hy).2]) (by linarith)
    rw [neg_sub_neg, neg_sub_neg, neg_sub_neg, abs_sub_comm p x, abs_sub_comm p y] at r
    exact r.trans (by linarith)

theorem noisy {x y p o e a b : ℝ} (hx : |x-o| ≤ |p-o| + 2*e)
    (hy : |y-o| ≤ |p-o| + 2*e) (he : 0 ≤ e)
    (ha : abs (a - |x-p|) ≤ e) (hb : abs (b - |y-p|) ≤ e) :
    abs (|a-b| - |x-y|) ≤ 6*e := by
  have aux (t : ℝ) (h : |(|x-p| - |y-p|) - t| ≤ 4*e) :
      abs (|a-b| - |t|) ≤ 6*e := by
    apply (abs_abs_sub_abs_le _ _).trans
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, (abs_le.mp hb).2, (abs_le.mp h).1],
      by linarith [(abs_le.mp ha).2, (abs_le.mp hb).1, (abs_le.mp h).2]⟩
  rcases endpoint hx hy he with h|h
  · exact aux _ h
  · rw [abs_sub_comm x y]
    exact aux _ h

end DeepThought.SquareEndpoint
