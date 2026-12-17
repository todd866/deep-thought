import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra used to exclude exceptional six-vertex sign patterns. -/
namespace DeepThought.SquareHexagon

theorem triangle (a b c : ℝ) (norm : 0 ≤ 3 + 2*(a+b+c)) :
    3+a+b+c ≥ 3/2 := by linarith

theorem conflicts (count loss : ℝ) (budget : loss < 221/100)
    (incidence : 3*count/2 ≤ 4*loss) : count < 6 := by linarith

theorem pairCost (t s : ℝ) (cs : s^2 ≤ 2+2*t) :
    (1-t)/2 ≤ 2-s := by
  nlinarith [sq_nonneg (s-2)]

theorem exceptional (t loss : ℝ) (budget : loss < 221/100)
    (cost : 1+t+4*((1-t)/2) ≤ loss) : 79/100 < t := by linarith

theorem overlap (z r t : ℝ) (ht : 79/100 < t)
    (mass : 2*r = 1+t) (bound : z ≤ 1-r) : z < 21/200 := by linarith

theorem spectrum (x y z : ℝ) (tr : x+y+z = 15)
    (minor : 23 ≤ x*y+x*z+y*z) : x < 40/3 := by
  have h : 23 ≤ x*(15-x)+(15-x)^2/4 := by
    rw [show 15-x = y+z by linarith]
    nlinarith [sq_nonneg (y-z)]
  by_contra! bad
  nlinarith [sq_nonneg (x-40/3)]

end DeepThought.SquareHexagon
