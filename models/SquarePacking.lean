import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Scalar bounds for isolated changes at finite precision. -/
namespace DeepThought.SquarePacking

theorem separation {r e d d' a b c f : ℝ}
    (signal : r/16 ≤ |a-b|) (base : |a-c| ≤ d/16)
    (changed : |b-f| ≤ d'/16) (quiet : |c-f| ≤ e)
    (close : d' ≤ d + 24*e) (noise : e ≤ r/256) :
    27*r/64 ≤ d := by
  have tri := abs_sub_le a c b
  have bridge := abs_sub_le c f b
  rw [abs_sub_comm f b] at bridge
  linarith

theorem chord {r z s : ℝ} (hr : 0 < r) (small : r ≤ 1/8)
    (hz : |z| ≤ 1/32) (hs : 0 ≤ s)
    (identity : s^2 = r^2*((1-z)*(2-r^2*(1-z)))) :
    11*r/8 ≤ s ∧ s ≤ 3*r/2 := by
  obtain ⟨l,u⟩ := abs_le.mp hz
  have k : 0 ≤ r^2*(1-z) := mul_nonneg (sq_nonneg _) (by linarith)
  have top : r^2*(1-z) ≤ (1/64)*(33/32) :=
    mul_le_mul (by nlinarith) (by linarith) (by linarith) (by norm_num)
  have lo := mul_le_mul (show (31:ℝ)/32 ≤ 1-z by linarith)
    (show (2:ℝ)-1/64*(33/32) ≤ 2-r^2*(1-z) by linarith)
    (by norm_num) (by linarith)
  have hi := mul_le_mul (show 1-z ≤ (33:ℝ)/32 by linarith)
    (show 2-r^2*(1-z) ≤ 2 by linarith) (by linarith) (by norm_num)
  have lower := mul_le_mul_of_nonneg_left lo (sq_nonneg r)
  have upper := mul_le_mul_of_nonneg_left hi (sq_nonneg r)
  constructor <;> nlinarith

theorem spread {r s t z w : ℝ} (hr : 0 < r) (small : r ≤ 1/8)
    (hs : 11*r/8 ≤ s) (ht : 11*r/8 ≤ t)
    (hz : |z| ≤ 1/32) (hw : |w| ≤ 1/32)
    (identity : s^2-t^2 = r^2*(w-z)*(2-r^2*(2-z-w))) :
    |s-t| ≤ r*|w-z| := by
  obtain ⟨l,u⟩ := abs_le.mp hz
  obtain ⟨v,y⟩ := abs_le.mp hw
  have k := mul_le_mul (show r^2 ≤ 1/64 by nlinarith)
    (show 2-z-w ≤ 3 by linarith) (by linarith) (by norm_num)
  have bound : |2-r^2*(2-z-w)| ≤ 2 :=
    abs_le.mpr ⟨by linarith, by nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ 2-z-w by linarith)]⟩
  have h := congrArg abs identity
  rw [sq_sub_sq, abs_mul, abs_of_pos (show 0 < s+t by linarith),
    abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r)] at h
  apply le_of_mul_le_mul_right _ (show 0 < s+t by linarith)
  rw [mul_comm |s-t|, h]
  have key := mul_le_mul_of_nonneg_left bound (mul_nonneg (sq_nonneg r) (abs_nonneg (w-z)))
  nlinarith [mul_le_mul_of_nonneg_left (show 2*r ≤ s+t by linarith) (mul_nonneg hr.le (abs_nonneg (w-z)))]

end DeepThought.SquarePacking
