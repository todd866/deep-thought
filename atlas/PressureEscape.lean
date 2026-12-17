import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepThought.PressureEscape

/-- Cauchy-Schwarz on the pressure flux, area and squared test norm. -/
theorem surfaceEscape (R M E π : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (hπ : 0 < π)
    (flux : (4*E)^2 ≤ (4*π*R^2*M^2)*(16*π/3*R^6)) :
    Real.sqrt 3 * E / (2*π*R^4) ≤ M := by
  apply (div_le_iff₀ (by positivity : 0 < 2*π*R^4)).mpr
  have hs : (Real.sqrt 3 * E)^2 ≤ (M*(2*π*R^4))^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact le_of_sq_le_sq hs (by positivity)

theorem meanVelocityLower (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (a b g h : V) (t eps : ℝ)
    (ht : 0 < t) (ha : ‖t • g - a‖ ≤ t * eps) (hb : ‖t • h - b‖ ≤ t * eps)
    (hgh : ‖g - h‖ ≤ eps) : ‖g‖ - 3 * eps / 2 ≤ ‖a + b‖ / (2 * t) := by
  have hid : (t • g - a) + (t • h - b) + t • (g - h) + (a + b) = t • g + t • g := by
    simp only [smul_sub]
    abel
  have hnorm : ‖t • g + t • g‖ = 2 * t * ‖g‖ := by
    rw [← add_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  have hgh' : ‖t • (g - h)‖ ≤ t * eps :=
    by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]; exact mul_le_mul_of_nonneg_left hgh ht.le
  have hchain := norm_add_le ((t • g - a) + (t • h - b) + t • (g - h)) (a + b)
  rw [hid, hnorm] at hchain
  apply (le_div_iff₀ (by positivity : 0 < 2*t)).mpr
  linarith [norm_add_le ((t • g - a) + (t • h - b)) (t • (g - h)),
    norm_add_le (t • g - a) (t • h - b)]

end DeepThought.PressureEscape
