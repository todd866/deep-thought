import ObserverPeriod

namespace DeepThought.ObserverReturn

theorem direction (a b c : ℝ) (sep : c^2 ≤ 1 - (2/7)^2) :
    (2/49)*(a^2+b^2) ≤ a^2+b^2+2*c*a*b := by
  have h : |c| ≤ 47/49 := by nlinarith [sq_abs c]
  have u := abs_le.mp h
  rcases le_total 0 (a*b) with hab|hab
  · nlinarith [sq_nonneg (a-b), mul_le_mul_of_nonneg_right u.1 hab]
  · nlinarith [sq_nonneg (a+b), mul_le_mul_of_nonpos_right u.2 hab]

theorem scale (N error noise ε : ℝ) (n : 0 ≤ N) (p : 0 ≤ noise)
    (energy : error^2 ≤ 49*38*N^2*noise^2) (small : 132*N*noise ≤ ε) :
    error + 2*(ε/3) ≤ ε := by
  have a := mul_nonneg n p
  have h : error ≤ 44*N*noise := by
    nlinarith [sq_nonneg (N*noise)]
  linarith

theorem phaseMargin (x y : ℝ) (near : |x-y| ≤ 2/21) (gap : 1/6 ≤ |y|) :
    1/14 ≤ |x| := by
  have h := abs_sub x (x-y)
  rw [sub_sub_cancel] at h
  linarith

end DeepThought.ObserverReturn
