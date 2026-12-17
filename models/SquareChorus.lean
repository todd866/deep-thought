import Mathlib.Tactic.Ring

/-! Polynomial identities behind the smooth clock. Variables are
integer numerators in common units, with denominators cleared. -/
namespace DeepThought.SquareChorus

def cross (k x y u v : Int) := (k+x)*(k+v) - (k+y)*(k+u)

theorem quarterAverage (k x y u v : Int) :
    cross k x y u v + cross k (-y) x (-v) u +
    cross k (-x) (-y) (-u) (-v) + cross k y (-x) v (-u) =
    4*(x*v-y*u) := by
  unfold cross
  ring

theorem rotation (x y a b : Int) :
    x*(b*x+a*y)-y*(a*x-b*y) = b*(x^2+y^2) := by
  ring

theorem fourthGap (m n x y : Int) :
    (m+n)*(m*x^2+n*y^2) - (m*x+n*y)^2 = m*n*(x-y)^2 := by
  ring

theorem separation (m n x y : Int) (hm : 0 < m) (hn : 0 < n)
    (hne : x ≠ y) :
    (m*x+n*y)^2 < (m+n)*(m*x^2+n*y^2) := by
  have pos : 0 < (x-y)^2 := by
    rw [pow_two]
    by_cases h : 0 < x-y
    · exact Int.mul_pos h h
    · have neg : x-y < 0 := by omega
      have hpos : 0 < y-x := by omega
      rw [show (x-y)*(x-y) = (y-x)*(y-x) by ring]
      exact Int.mul_pos hpos hpos
  apply sub_pos.mp
  rw [fourthGap]
  exact Int.mul_pos (Int.mul_pos hm hn) pos

end DeepThought.SquareChorus
