import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Squared row score multiplied by three. The apex has weight q. -/
namespace DeepThought.SquarePlane
noncomputable section

def score (B H q : ℝ) := (1-q)*(B+q*H)

theorem threshold (r : ℝ) :
    16*(1+2*r) ≤ 8*(1-r) ↔ r ≤ -1/5 := by
  constructor <;> intro h <;> linarith

theorem tilt (r x : ℝ) (hr : 2*r = 3*x-1) :
    r ≤ -1/5 ↔ x ≤ 1/5 := by
  constructor <;> intro h <;> linarith

theorem base (B H q : ℝ) (h : H ≤ B) (hh : 0 ≤ H) (hq : 0 ≤ q) :
    score B H q ≤ score B H 0 := by
  unfold score
  linarith [mul_nonneg hq (sub_nonneg.mpr h), mul_nonneg hh (sq_nonneg q)]

theorem feasible (B H p : ℝ) (hb : 0 ≤ B) (h : B < H)
    (hp : 2*H*p = H-B) : 0 < p ∧ p < 1 := by
  have hh : 0 < 2*H := by linarith
  constructor
  · by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hh.le hn]
  · by_contra! hn
    linarith [mul_le_mul_of_nonneg_left hn hh.le]

theorem gap (B H p q : ℝ) (hp : 2*H*p = H-B) :
    score B H p - score B H q = H*(q-p)^2 := by
  unfold score
  linear_combination (q-p)*hp

theorem unique (B H p q : ℝ) (hh : 0 < H)
    (hp : 2*H*p = H-B) (hne : q ≠ p) : score B H q < score B H p := by
  apply sub_pos.mp
  rw [gap B H p q hp]
  exact mul_pos hh (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

theorem orthogonal (r : ℝ) :
    (8*(1-r) + 16*(1+2*r))^2 - 4*(16*(1+2*r))*9 = 576*r^2 := by
  ring

end
end DeepThought.SquarePlane
