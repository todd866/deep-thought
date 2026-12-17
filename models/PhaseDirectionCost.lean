import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace DeepThought.PhaseDirectionCost

/-- A is the total missing peak mass, C its distance penalty. -/
theorem forced_cost {A C : ℝ} (capacity : A^2 ≤ 24*C)
    (lost : 0.0065 ≤ 0.05*A + 2*C) : 0.0005 ≤ C := by
  by_cases h : A ≤ 0.11
  · linarith
  · nlinarith

theorem penalty {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ax : x ≤ 0.1) (ay : y ≤ 0.1) (az : z ≤ 0.1) :
    30*x*y*z ≤ x^2+y^2+z^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ax) (mul_nonneg hy hz),
    mul_nonneg (sub_nonneg.mpr ay) (mul_nonneg hx hz),
    mul_nonneg (sub_nonneg.mpr az) (mul_nonneg hx hy),
    sq_nonneg (x-y), sq_nonneg (y-z), sq_nonneg (z-x)]

/-- Order the three absolute flip imbalances so x is smallest. -/
theorem private_floor {x y z C : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) (xz : x ≤ z)
    (ay : y ≤ 0.1) (az : z ≤ 0.1) (cost : 0.0005 ≤ C)
    (balance : x^2+y^2+z^2 ≤ 16*C) :
    0.511 ≤ 0.5105 + 2*C - 2*x*y*z := by
  have big := penalty hx (hx.trans xy) (hx.trans xz) (xy.trans ay) ay az
  by_cases h : x ≤ 0.055
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (hx.trans xy) (hx.trans xz)),
      sq_nonneg (y-z), sq_nonneg x]
  · nlinarith [sq_nonneg (y-x), sq_nonneg (z-x),
      mul_nonneg hx (sub_nonneg.mpr xy), mul_nonneg hx (sub_nonneg.mpr xz)]

end DeepThought.PhaseDirectionCost
