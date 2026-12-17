import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepThought.CubicMemory
noncomputable section

def p (x : ℝ) := x^3-3*x

def energy (x y : ℝ) :=
  (x^3-3*x*y^2-3*x)^2 + (3*x^2*y-y^3-3*y)^2

theorem folds (x : ℝ) :
    p x - 2 = (x+1)^2*(x-2) ∧ p x + 2 = (x-1)^2*(x+2) := by
  unfold p
  constructor <;> ring

/-- On either circle the other critical value is no closer. -/
theorem clearance (a b : ℝ) (h : (a-2)^2+b^2=4) :
    4 ≤ (a+2)^2+b^2 := by
  nlinarith [sq_nonneg a, sq_nonneg b]

theorem wall (x y : ℝ) (h : x^2=1) : 4 ≤ energy x y := by
  have e : x^3-3*x*y^2-3*x = -x*(2+3*y^2) := by
    rw [pow_succ,h]
    ring
  unfold energy
  rw [e,mul_pow,neg_sq,h]
  nlinarith [sq_nonneg y,sq_nonneg (3*x^2*y-y^3-3*y)]

/-- Any continuous path out of the middle well to either outer
well must pay at least four, even with complex displacement. -/
theorem unavoidable (x y : ℝ → ℝ) (c : Continuous x) (start : x 0 = 0)
    (stop : (x 1)^2 = 3) : ∃ t ∈ Set.Icc (0:ℝ) 1, 4 ≤ energy (x t) (y t) := by
  have h : (1:ℝ) ∈ Set.Icc ((x 0)^2) ((x 1)^2) := by rw [start,stop]; constructor <;> norm_num
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (a := (0:ℝ)) (b := 1)
    zero_le_one (c.pow 2).continuousOn h
  exact ⟨t,ht,wall _ _ eq⟩

theorem attain (x : ℝ) (h : x^2 ≤ 3) : energy x 0 ≤ 4 := by
  have e : 4 - energy x 0 = (x^2-1)^2*(4-x^2) := by unfold energy; ring
  linarith [mul_nonneg (sq_nonneg (x^2-1)) (show 0 ≤ 4-x^2 by linarith)]

end
end DeepThought.CubicMemory
