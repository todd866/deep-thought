import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Cleared weighted bound for an edge of the private cue triangle. -/
namespace DeepThought.SquareSwap
noncomputable section

def edge (m k l c d : ℝ) : ℝ :=
  (1+k)*(1+l*c-m*d)+m*(-m*l-m*c+l*d)

theorem weighted (m k l c d x y : ℝ) (circle : m^2+k^2=1)
    (pos : 0 < 1+m)
    (hx : x^2 = 1-m*l+(l-m)*(c+d))
    (hy : y^2 = 1+m*l+(l+m)*(c-d)) :
    k*(x+y)^2 ≤ 2*edge m k l c d := by
  have key : (1+m)*(2*edge m k l c d-k*(x+y)^2) = ((1+m)*x-k*y)^2 := by
    unfold edge
    linear_combination -(1+m)*(1+k+m)*hx - (1+m)*(1+k-m)*hy - y^2*circle
  have h := sq_nonneg ((1+m)*x-k*y)
  rw [← key] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h pos)

theorem upper (m k c d : ℝ) (circle : m^2+k^2=1) :
    edge m k 1 c d = k*((1+k)*(1+c)-m*d) := by
  unfold edge
  linear_combination -(1+c)*circle

theorem lower (m k c d : ℝ) (circle : m^2+k^2=1)
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hle : m ≤ 1) (hd : c-d ≤ 1) :
    edge m k m c d ≤ k*(1+m)*(1+k) := by
  have h : k*(1+m)*(1+k)-edge m k m c d = m*(1+k-m)*(1-c+d) := by
    unfold edge
    linear_combination (1+m)*circle
  apply sub_nonneg.mp
  rw [h]
  exact mul_nonneg (mul_nonneg hm (by linarith)) (by linarith)

theorem flip (m k l c d : ℝ) : edge (-m) k l c (-d) = edge m k l c d := by
  unfold edge
  ring

theorem interpolate (m k t a c d z : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : edge m k a c d ≤ z) (hb : edge m k 1 c d ≤ z) :
    edge m k ((1-t)*a+t) c d ≤ z := by
  have h : edge m k ((1-t)*a+t) c d = (1-t)*edge m k a c d + t*edge m k 1 c d := by
    unfold edge
    ring
  rw [h]
  linarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hb ht]

end
end DeepThought.SquareSwap
