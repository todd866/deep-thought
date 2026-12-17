import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Error amplification for a regularized second Gram row. -/
namespace DeepThought.SquareGramReadout

theorem product_error {a b x y D e : ℝ} (ha : |a| ≤ D) (hy : |y| ≤ D)
    (hx : |x-a| ≤ e) (hb : |y-b| ≤ e) :
    |x*y-a*b| ≤ 2*e*D := by
  rw [show x*y-a*b = (x-a)*y + a*(y-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have k := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  linarith

theorem complete {a b x y D P t e c z : ℝ}
    (pos : 0 < D) (ha : |a| ≤ D) (hy : |y| ≤ D)
    (hx : |x-a| ≤ 3*e) (hb : |y-b| ≤ 3*e)
    (rank : a*b = t*P) (ht : |t| ≤ D) (hp : |P-D| ≤ 4*e)
    (first : |z-c| ≤ 2*e) :
    |z + x*y/D - (c+t)| ≤ 12*e := by
  have h := product_error ha hy hx hb
  have k : |t*(P-D)| ≤ D*(4*e) := by
    rw [abs_mul]
    exact mul_le_mul ht hp (abs_nonneg _) pos.le
  have second : |x*y/D-t| ≤ 10*e := by
    rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos]
    rw [show x*y-D*t = (x*y-a*b) + t*(P-D) by rw [rank]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  rw [show z+x*y/D-(c+t) = (z-c)+(x*y/D-t) by ring]
  exact (abs_add_le _ _).trans (by linarith)

theorem height {c u s B e : ℝ} (unit : c*c+s*s = 1)
    (hc : |c| ≤ 1) (hu : |u| ≤ 1) (err : |u-c| ≤ e)
    (pivot : 1-u*u ≤ B) : s*s ≤ B+2*e := by
  have h := (abs_le.mp (product_error hc hu err err)).2
  linarith

theorem clip_safe {s t D : ℝ} (hs : s*s ≤ D) (ht : t*t ≤ D) :
    |s*t| ≤ D := by
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (s+t)]
  · nlinarith [sq_nonneg (s-t)]

theorem clip_error {a x D e : ℝ} (ha : |a| ≤ D) (hx : |x-a| ≤ e) :
    |max (-D) (min D x) - a| ≤ e := by
  obtain ⟨l,u⟩ := abs_le.mp ha
  obtain ⟨p,q⟩ := abs_le.mp hx
  rcases le_total D x with h|h
  · rw [min_eq_left h, max_eq_right (by linarith : -D ≤ D)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [min_eq_right h]
  rcases le_total (-D) x with k|k
  · rwa [max_eq_right k]
  rw [max_eq_left k]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end DeepThought.SquareGramReadout
