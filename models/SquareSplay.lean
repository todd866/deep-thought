import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar gap recurrence for one step of length sixteen.
    The source j is the jump per rank plus the adjacent frequency difference. -/
namespace DeepThought.SquareSplay
noncomputable section

def step (g j c : ℝ) := g + 16*(j-c*g)

theorem factors (c : ℝ) (lo : 1/32 ≤ c) (hi : c ≤ 3/64) :
    1/4 ≤ 1-16*c ∧ 1-16*c ≤ 1/2 := by
  constructor <;> linarith

theorem bounds (g j c : ℝ) (hg : 0 ≤ g) (lo : 1/32 ≤ c) (hi : c ≤ 3/64) :
    g/4+16*j ≤ step g j c ∧ step g j c ≤ g/2+16*j := by
  unfold step
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right lo hg,
    mul_le_mul_of_nonneg_right hi hg]

theorem positive (g j c : ℝ) (hg : 0 ≤ g) (hj : 0 < j) (hi : c ≤ 3/64) :
    0 < step g j c := by
  unfold step
  nlinarith [mul_le_mul_of_nonneg_right hi hg]

theorem stationary (g j c : ℝ) (hg : 0 < g) (lo : 1/32 ≤ c)
    (fixed : step g j c = g) : 0 < j := by
  unfold step at fixed
  nlinarith [mul_le_mul_of_nonneg_right lo hg.le]

theorem inverse (g j c : ℝ) :
    step g j c - 16*j = (1-16*c)*g := by
  unfold step
  ring

theorem separation (g jump x y : ℝ) (cut : jump ≤ x-y) (hg : 0 < g)
    (c : ℝ) (lo : 1/32 ≤ c) (fixed : step g (jump+y-x) c = g) : False := by
  linarith [stationary g _ c hg lo fixed]

end
end DeepThought.SquareSplay
