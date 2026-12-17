import ObserverFrame

namespace DeepThought.ObserverRiesz

-- A nonnegative linear majorant for each fourth-power factor.
theorem fourth (r x : ℝ) (hr : 0 ≤ r) (h : r ≤ 1) (hx : |x| ≤ 1) :
    (1+r*x)^4 ≤ (1+7*r^2) + 4*r*(1+r^2)*x := by
  have z : x^2 ≤ 1 := by
    have a := abs_le.mp hx
    nlinarith
  have a : (1+r*x)^2 ≤ 1+2*r*x+r^2 := by
    nlinarith [mul_le_mul_of_nonneg_left z (sq_nonneg r)]
  calc
    _ = ((1+r*x)^2)^2 := by ring
    _ ≤ (1+2*r*x+r^2)^2 := pow_le_pow_left₀ (sq_nonneg _) a _
    _ ≤ _ := by
      have b : r^2 ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left z (sq_nonneg r),
        mul_le_mul_of_nonneg_left b (sq_nonneg r)]

-- Two Cauchy bounds: tail correlation squared ≤ variance times
-- tilted second moment, whose square ≤ fourth moment times tail mass.
theorem smallVariance (r v corr second fourthMoment p : ℝ)
    (hr : 0 < r) (vBound : v ≤ r^2) (s : 0 ≤ second)
    (bias : r/8 ≤ corr) (first : corr^2 ≤ v*second)
    (next : second^2 ≤ fourthMoment*p) :
    1/4096 ≤ fourthMoment*p := by
  have t : r^2*(1/64) ≤ r^2*second := by
    nlinarith [mul_le_mul_of_nonneg_right vBound s]
  have u := le_of_mul_le_mul_left t (by positivity : 0 < r^2)
  nlinarith

theorem largeVariance (v p : ℝ) (pos : 0 < v) (tail : (v/2)^2 ≤ 12*v^2*p) :
    1/48 ≤ p := by
  apply le_of_mul_le_mul_left _ (show 0 < v^2 by positivity)
  nlinarith

theorem transfer (r sampled perturbation : ℝ)
    (hit : r/8 ≤ |sampled|) (near : |perturbation| ≤ r/16) :
    r/16 ≤ |sampled + perturbation| := by
  have h := abs_sub (sampled+perturbation) perturbation
  rw [add_sub_cancel_right] at h
  linarith

end DeepThought.ObserverRiesz
