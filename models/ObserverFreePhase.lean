import ObserverMenu

noncomputable section
namespace DeepThought.ObserverFreePhase
open Real ObserverBandwidth

-- Choosing the initial phase consumes one fixed observation.
theorem anchor {k : ℕ} (s : ℝ) (t : Fin k → ℝ) (L : ℝ) (hL : 0 < L) :
    ∃ a : ℝ, L ≤ a ∧ a ≤ 6^k * L ∧ ∃ p : ℝ, ∃ y : ℝ → ℝ,
      ∀ u, u = s ∨ (∃ i, u = t i) →
        |y u| ≤ 1/4 ∧ |y u - sin (a*u+p)| ≤ 1/4 := by
  obtain ⟨a,lo,hi,w,h⟩ := midpoint (fun i => t i - s) L hL
  refine ⟨a,lo,hi,-(a*s),fun u => sin (a*u + -(a*s))/2,?_⟩
  intro u hu
  rcases hu with rfl | ⟨i,rfl⟩
  · norm_num
  · have b := h i
    change |w (t i-s)| ≤ 1/4 ∧ |w (t i-s) - sin (a*(t i-s))| ≤ 1/4 at b
    rw [mul_sub] at b
    simp only [abs_le, sub_eq_add_neg] at b ⊢
    constructor <;> constructor <;> linarith

-- A single adversarial reading exists throughout the closed failure arc.
theorem failArc (v : ℝ) (n : ℤ) (lo : (n:ℝ)-1/6 ≤ v) (hi : v ≤ (n:ℝ)+1/6) :
    ∃ y : ℝ, |y| ≤ 1/4 ∧ |y - sin (π*v)| ≤ 1/4 := by
  let u := (v-n)*π
  have z : |u| ≤ π/6 := by
    unfold u
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right lo pi_pos.le,
      mul_le_mul_of_nonneg_right hi pi_pos.le]
  have b : |sin (π*v)| ≤ 1/2 := by
    rw [show π*v = u+n*π by unfold u; ring, sin_add_int_mul_pi, abs_mul,
      abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos]), ← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg u,pi_pos])
      (by linarith [pi_pos]) z
  refine ⟨sin (π*v)/2,?_⟩
  rw [abs_le] at b
  simp only [abs_le]
  constructor <;> constructor <;> linarith

end DeepThought.ObserverFreePhase
