import ObserverOffset
namespace DeepThought.ObserverRank
open Real

theorem align (x : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ x*s = |x| := by
  rcases le_total 0 x with h|h
  · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, mul_one]⟩
  · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h, mul_neg_one]⟩

theorem high (x : ℝ) (h : |x| ≤ 1/8) : 99/100 ≤ cos x := by
  rw [abs_le] at h
  nlinarith [one_sub_sq_div_two_le_cos (x := x)]

theorem phases (s r : ℝ) (hs : s = 1 ∨ s = -1) (hr : r = 1 ∨ r = -1) :
    ∃ t : ℝ, 99/100 ≤ sin t ∧ sin (64*t) = s*cos (π/128) ∧ sin (4096*t) = r := by
  let u := s*(π/128)+r*(π/8192)
  refine ⟨u+π/2, ?_, ?_, ?_⟩
  · rw [sin_add_pi_div_two]
    apply high
    unfold u
    rcases hs with h|h <;> rcases hr with k|k <;> rw [h,k,abs_le] <;>
      constructor <;> linarith [pi_pos,pi_lt_four]
  · rw [show (64:ℝ) = 2^(4+2) by norm_num, ObserverTicks.offset, show (2:ℝ)^(4+2)*u =
        r*(π/128)+s*(π/2) by unfold u; ring]
    rcases hs with h|h <;> rcases hr with k|k <;>
      simp [h,k, sin_add, cos_neg]
  · rw [show (4096:ℝ) = 2^(10+2) by norm_num, ObserverTicks.offset,
      show (2:ℝ)^(10+2)*u = r*(π/2)+s*(↑(16:ℕ)*(2*π)) by unfold u; push_cast; ring]
    rcases hs with h|h <;> rcases hr with k|k <;>
      simp [h,k, sin_add, cos_neg] <;> exact_mod_cast cos_nat_mul_two_pi 16

-- The triple 0,6,12 shares one sampled frequency pair on a 13-tick grid.
theorem triple (a b c : ℝ) (ha : 0 ≤ a) (mass : 3/2 ≤ a+|b|+|c|) :
    ∃ t : ℝ, 1 < sin t * (a*sin t + b*sin (64*t) + c*sin (4096*t)) := by
  obtain ⟨s,hs,hb⟩ := align b
  obtain ⟨r,hr,hc⟩ := align c
  obtain ⟨t,p,q,w⟩ := phases s r hs hr
  refine ⟨t, ?_⟩
  rw [q,w,← mul_assoc b,hb,hc]
  have h := high (π/128) (by rw [abs_le]; constructor <;> linarith [pi_pos,pi_lt_four])
  have low : 7/5 ≤ a*sin t + |b| * cos (π/128) + |c| := by
    nlinarith [abs_nonneg c, mul_le_mul_of_nonneg_left h (abs_nonneg b)]
  nlinarith

end DeepThought.ObserverRank
