import ThinJoint

namespace DeepThought.CriticalJoint
open Finset
noncomputable section

def tent (x : ℝ) := min x (1-x)

theorem forced (x f : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (h : |f-1| ≤ x^2+(1-x)^2) : tent x ≤ f := by
  rw [abs_le] at h
  unfold tent
  rcases le_total x (1-x) with e | e
  · rw [min_eq_left e]
    nlinarith
  · rw [min_eq_right e]
    nlinarith

theorem segment (x z s : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1)
    (hs : 0 ≤ s) (ht : s ≤ 1) :
    s * tent z ≤ tent ((1-s)*x + s*z) := by
  unfold tent
  apply le_min
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_left z (1-z)) hs]
  · nlinarith [mul_le_mul_of_nonneg_left (min_le_right z (1-z)) hs]

/-- The two segments on opposite sides of a crossed cut each carry
at most the CDF discrepancy. -/
theorem crossing (x y z w e : ℝ)
    (first : w*(z-x)/2 ≤ e) (last : w*(y-z)/2 ≤ e) :
    w*(y-x) ≤ 4*e := by linarith

theorem charge (length mass w e : ℝ) (p : 0 < w) (pe : 0 ≤ e)
    (pm : 0 ≤ mass) (gap : mass ≤ e) (bound : w*length ≤ 4*e) :
    length*mass ≤ 4*e^2/w := by
  rw [le_div_iff₀ p]
  linarith [mul_le_mul_of_nonneg_right bound pm, mul_le_mul_of_nonneg_left gap pe]

/-- Crossing a sign wall pays for both clipped magnitudes. -/
theorem wall (x y a b L : ℝ) (u : x ≤ 1/2) (v : 1/2 ≤ y)
    (left : a ≤ L*(1/2-x)) (right : b ≤ L*(y-1/2)) :
    a+b ≤ L*|x-y| := by
  rw [abs_of_nonpos (sub_nonpos.mpr (u.trans v))]
  linarith

theorem roundedFloor (h r m err : ℝ) (avg : r/2 ≤ m)
    (cell : h/2 ≤ m) (p : 0 ≤ h) (small : |err| ≤ h/8) :
    r/4 ≤ m+err := by
  linarith [(abs_le.mp small).1]

end
end DeepThought.CriticalJoint
