import ObserverBandwidth

noncomputable section
namespace DeepThought.ObserverMenu
open Real ObserverBandwidth

-- Frequency and time are normalized so the clean signal is sin(π*x*t).
theorem detect (x t y : ℝ) (n : ℤ)
    (lo : (n:ℝ)+1/6 < x*t) (hi : x*t < (n:ℝ)+5/6)
    (noise : |y - sin (π*x*t)| ≤ 1/4) : 1/4 < |y| := by
  let u := (x*t-n)*π
  have l : π/6 < u := by unfold u; nlinarith [mul_lt_mul_of_pos_right lo pi_pos]
  have h : u < 5*π/6 := by unfold u; nlinarith [mul_lt_mul_of_pos_right hi pi_pos]
  have s : 1/2 < sin u := by
    rw [← sin_pi_div_six]
    by_cases e : u ≤ π/2
    · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) e l
    · rw [← sin_pi_sub u]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
  have eq : |sin (π*x*t)| = |sin u| := by
    rw [show π*x*t = u+n*π by unfold u; ring, sin_add_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have w := abs_sub_abs_le_abs_sub (sin (π*x*t)) y
  rw [abs_sub_comm (sin (π*x*t)) y] at w
  linarith [le_abs_self (sin u)]

theorem transfer (R x b t q : ℝ) (n : ℤ)
    (hx : 0 ≤ x) (hr : x ≤ R) (ht : 0 ≤ t) (hu : t ≤ 8)
    (freq : |x-b| ≤ 1/800) (clock : R*|q-t| ≤ 1/100)
    (lo : (n:ℝ)+1/5 ≤ b*t) (hi : b*t ≤ (n:ℝ)+4/5) :
    (n:ℝ)+1/6 < x*q ∧ x*q < (n:ℝ)+5/6 := by
  have a : |x*(q-t)| ≤ 1/100 := by
    rw [abs_mul, abs_of_nonneg hx]
    exact (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans clock
  have c : |(x-b)*t| ≤ 1/100 := by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul freq hu ht (by norm_num)).trans (by norm_num)
  rw [abs_le] at a c
  constructor <;> linarith

theorem blindGrid (D : ℝ) (hd : 0 < D) (m : ℤ) :
    sin (π*D*(m/D)) = 0 := by
  rw [show π*D*(m/D) = m*π by field_simp, sin_int_mul_pi]

end DeepThought.ObserverMenu
