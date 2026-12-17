import ObserverBinary

noncomputable section
namespace DeepThought.ObserverTicks
open Real

def deviation (m : ℕ) (t : ℝ) :=
  sin t * (sin (2^m*t) + sin (2^(m+1)*t)/4)

theorem blind (m k : ℕ) :
    deviation m (2*π*k/2^(m+1)) = 0 := by
  unfold deviation
  rw [show (2:ℝ)^m * (2*π*k/2^(m+1)) = k*π by rw [pow_succ]; field_simp,
      show (2:ℝ)^(m+1)*(2*π*k/2^(m+1)) = (↑(2*k : ℕ):ℝ)*π by push_cast; field_simp,
      sin_nat_mul_pi, sin_nat_mul_pi]
  norm_num

theorem offset (n : ℕ) (u : ℝ) :
    sin (2^(n+2)*(u+π/2)) = sin (2^(n+2)*u) := by
  rw [mul_add, show (2:ℝ)^(n+2)*(π/2) = (↑(2^n : ℕ):ℝ)*(2*π) by
    push_cast; rw [pow_add]; ring, sin_add_nat_mul_two_pi]

theorem visible (n : ℕ) :
    ∃ t : ℝ, 1 < deviation (n+2) t := by
  let u := π/3/2^(n+2)
  have pos : 0 < u := by unfold u; positivity
  have small : u < 1/3 := by
    unfold u
    apply (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(n+2))).mpr
    linarith [pi_lt_four, pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 2 ≤ n+2 by omega)]
  have c : 17/18 ≤ cos u := by nlinarith [one_sub_sq_div_two_le_cos (x := u)]
  have s : 86/100 < sin (π/3) := by
    rw [sin_pi_div_three]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg (3:ℝ)]
  refine ⟨u+π/2, ?_⟩
  have a : (2:ℝ)^(n+2)*u = π/3 := by unfold u; field_simp
  have b : (2:ℝ)^(n+2+1)*u = π-π/3 := by rw [pow_succ]; linarith
  rw [deviation, sin_add_pi_div_two, offset n, show n+2+1 = (n+1)+2 by omega,
      offset (n+1), a, show n+1+2 = n+2+1 by omega, b, sin_pi_sub]
  nlinarith

end DeepThought.ObserverTicks
