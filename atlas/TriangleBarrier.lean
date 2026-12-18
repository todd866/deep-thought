import Mathlib

namespace DeepThought.TriangleBarrier

theorem slopeCap (a u v L : ℝ) (ha : 1/4 < a) (ha' : a ≤ 1/2)
    (hu : 2*a ≤ u) (circle : u^2 + v^2 = 1)
    (hl : 0 < L) (slope : L^2*(16*a^2-1) = (a+u)^2) :
    |v| ≤ L := by
  have pos : 0 < 16*a^2-1 := by nlinarith
  have h : 3/4 ≤ L^2 := by
    apply le_of_mul_le_mul_right _ pos
    nlinarith [sq_nonneg (u-2*a), mul_nonneg (show 0 ≤ a by linarith)
      (show 0 ≤ u-2*a by linarith)]
  nlinarith [sq_abs v]

theorem symmetric (a b k : ℝ) (ha : 1/4 < a)
    (circle : b^2 = 1-a^2) (hk : 0 < k) (slope : k^2*(16*a^2-1) = 1) :
    b*3 ≤ k*(a+1)*(4*a+1) := by
  have pos : 0 < 16*a^2-1 := by nlinarith
  have sq : (b*3)^2 ≤ (k*(a+1)*(4*a+1))^2 := by
    apply le_of_mul_le_mul_right _ pos
    rw [mul_pow b, circle]
    have nonneg : 0 ≤ (a+1)*(4*a+1)*10*(2*a-1)^2 := by positivity
    linear_combination nonneg - (a+1)^2*(4*a+1)^2 * slope
  nlinarith [show 0 < k*(a+1)*(4*a+1) by positivity]

theorem intercept (a b k u Q : ℝ) (ha : 1/4 < a) (hb : 0 < b)
    (hk : 0 < k) (hu : 1/4 < u) (cap : u ≤ 1)
    (sym : b*3 ≤ k*(a+1)*(4*a+1))
    (bound : (k*(a+u)+b)*Q < b) :
    -1/4 < a-(a+u)*Q := by
  have h : b*(4*u-1) ≤ k*(a+u)*(4*a+1) := by
    have aux := mul_le_mul_of_nonneg_right sym (show 0 ≤ 4*u-1 by linarith)
    have extra : 0 ≤ k*(4*a+1)^2*(1-u) := by
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ k*(a+u)+b by positivity)
  linarith [mul_lt_mul_of_pos_left bound (show 0 < a+u by positivity)]

theorem crossing (L b v Y Z t : ℝ) (hv : |v| ≤ L)
    (hy : L*Y < t) (hz : L*Z < t)
    (edge : 2*t+b*(Y+Z)+v*(Z-Y) ≤ b) :
    (L+b)*(Y+Z) < b := by
  obtain ⟨lo, hi⟩ := abs_le.mp hv
  rcases le_total Y Z with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ L+v by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ L-v by linarith)]

/-- Reduced geometric impossibility, with k the tangent slope. -/
theorem barrier (a b u v k Y Z t : ℝ)
    (ha : 1/4 < a) (ha' : a ≤ 1/2) (hb : 0 < b) (hgap : 2*a ≤ u)
    (outer : b^2 = 1-a^2) (third : u^2+v^2 = 1)
    (hk : 0 < k) (tan : k^2*(16*a^2-1) = 1)
    (hy : k*(a+u)*Y < t) (hz : k*(a+u)*Z < t)
    (edge : 2*t+b*(Y+Z)+v*(Z-Y) ≤ b)
    (disk : a-(a+u)*(Y+Z) ≤ -1/4) : False := by
  have hu : 1/4 < u := by linarith
  have cap : u ≤ 1 := by nlinarith [sq_nonneg v]
  have hs : (k*(a+u))^2*(16*a^2-1) = (a+u)^2 := by
    linear_combination (a+u)^2 * tan
  have hv := slopeCap a u v (k*(a+u)) ha ha' hgap third (by positivity) hs
  have bound := crossing _ _ _ _ _ _ hv hy hz edge
  exact (not_lt_of_ge disk) (intercept a b k u (Y+Z) ha hb hk hu cap
    (symmetric a b k ha outer hk tan) bound)

/-- Rotate a strict separator through a half turn. The row must meet
the positive horizontal ray. The parameter includes its initial offset. -/
theorem rayHit (x y : ℝ → ℝ) (cont : Continuous y)
    (sep : ∀ t, 0 < x t * Real.cos t + y t * Real.sin t) :
    ∃ t, y t = 0 ∧ 0 < x t := by
  have lo := sep (-(Real.pi/2))
  have hi := sep (Real.pi/2)
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] at lo
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at hi
  have hp := Real.pi_pos
  obtain ⟨t,ht,zero⟩ := intermediate_value_Icc (f := y)
    (show -(Real.pi/2) ≤ Real.pi/2 by linarith) cont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (y (-(Real.pi/2))) (y (Real.pi/2)) from
      ⟨by linarith, by linarith⟩)
  have cos := Real.cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1], ht.2⟩
  have h := sep t
  rw [zero, zero_mul, add_zero] at h
  exact ⟨t,zero,pos_of_mul_pos_left h cos⟩

end DeepThought.TriangleBarrier
