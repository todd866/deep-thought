import ObserverTicks

noncomputable section
namespace DeepThought.ObserverOffset
open Real ObserverTicks

-- x is phase at the lowest of the three hidden frequencies.
def mix (a x : ℝ) := a*sin x + sin (2*x) + sin (2*(2*x))/4

theorem cancel (x : ℝ) :
    ∃ a : ℝ, |a| ≤ 3 ∧ ∀ k : ℕ, mix a (x+k*(2*π)) = 0 := by
  let a := -cos x * (2+cos (2*x))
  refine ⟨a, ?_, ?_⟩
  · unfold a
    rw [abs_mul, abs_neg]
    have b := abs_le.mp (abs_cos_le_one (2*x))
    have h : |2+cos (2*x)| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans h
  · intro k
    unfold mix a
    rw [sin_two_mul (2*_ ), sin_two_mul, sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi,
        show 2*(x+k*(2*π)) = 2*x+(↑(2*k : ℕ):ℝ)*(2*π) by push_cast; ring,
        cos_add_nat_mul_two_pi]
    ring

theorem flip (a : ℝ) :
    43/40 < mix a (π/6) ∨ 43/40 < mix a (π/6-π) := by
  have s : 86/100 < sin (π/3) := by
    rw [sin_pi_div_three]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3), sqrt_nonneg (3:ℝ)]
  have f : ∀ y : ℝ, mix a (y-π) = mix a y - 2*a*sin y := by
    intro y
    unfold mix
    rw [sin_sub_pi, mul_sub, sin_sub_two_pi, mul_sub 2 (2*y),
      show 2*(2*y)-2*(2*π) = 2*(2*y)-2*π-2*π by ring, sin_sub_two_pi, sin_sub_two_pi]
    ring
  rw [f]
  unfold mix
  rw [show 2*(π/6) = π/3 by ring, show 2*(π/3) = π-π/3 by ring, sin_pi_sub]
  by_contra! h
  linarith

theorem witness (n : ℕ) (a : ℝ) :
    ∃ t : ℝ, 1 < sin t * mix a (2^(n+4)*t) := by
  obtain ⟨x,b,h⟩ : ∃ x : ℝ, |x| ≤ π ∧ 43/40 < mix a x := by
    rcases flip a with p|p
    · exact ⟨π/6, abs_le.mpr ⟨by linarith [pi_pos],by linarith [pi_pos]⟩,p⟩
    · exact ⟨π/6-π, abs_le.mpr ⟨by linarith [pi_pos],by linarith [pi_pos]⟩,p⟩
  let u := x/2^(n+4)
  have small : |u| ≤ 1/4 := by
    unfold u
    rw [abs_div, abs_of_pos (by positivity : 0 < (2:ℝ)^(n+4))]
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(n+4))).mpr
    linarith [pi_lt_four, pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 4 ≤ n+4 by omega)]
  have c : 31/32 ≤ cos u := by
    rw [abs_le] at small
    nlinarith [one_sub_sq_div_two_le_cos (x := u)]
  have p (k : ℕ) : sin (2^(k+2)*(u+π/2)) = sin (2^(k+2)*u) := offset k u
  refine ⟨u+π/2, ?_⟩
  unfold mix
  rw [sin_add_pi_div_two, ← mul_assoc 2, ← mul_assoc 2, ← pow_succ', ← pow_succ',
      p (n+2), p (n+3), p (n+4)]
  have hu : (2:ℝ)^(n+4)*u = x := by unfold u; field_simp
  rw [pow_succ' _ (n+5), pow_succ' _ (n+4), mul_assoc, mul_assoc, hu]
  rw [show 2*2^(n+4)*u = 2*x by rw [mul_assoc, hu]]
  unfold mix at h
  nlinarith

end DeepThought.ObserverOffset
