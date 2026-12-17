import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace DeepThought.WriteBound

/-- At least one of the two distances from the critical points is ≥ 1. -/
theorem far (z : ℂ) : 1 ≤ ‖z+1‖ ∨ 1 ≤ ‖z-1‖ := by
  have h := norm_sub_le (z+1) (z-1)
  rw [show z+1-(z-1) = (2:ℂ) by ring, Complex.norm_ofNat] at h
  by_contra! no
  linarith

theorem half (z : ℂ) (h : 1 ≤ ‖z+1‖)
    (sep : 1 ≤ ‖z^3-3*z+2‖) : 9/2 ≤ ‖3*(z^2-1)‖^2 := by
  have w := norm_add_le (z+1) 1
  rw [show z+1+1 = z+2 by ring, norm_one] at w
  have e : ‖z+2‖ ≤ 2*‖z+1‖^2 := by nlinarith
  rw [show z^3-3*z+2 = (z-1)^2*(z+2) by ring, norm_mul,norm_pow] at sep
  rw [show z^2-1 = (z-1)*(z+1) by ring,norm_mul,norm_mul,
    Complex.norm_ofNat,mul_pow,mul_pow]
  linarith [mul_le_mul_of_nonneg_left e (sq_nonneg ‖z-1‖)]

theorem stiffness (z : ℂ) (left : 1 ≤ ‖z^3-3*z+2‖)
    (right : 1 ≤ ‖z^3-3*z-2‖) : 9/2 ≤ ‖3*(z^2-1)‖^2 := by
  rcases far z with h|h
  · exact half z h left
  · have a : 1 ≤ ‖-z+1‖ := by rwa [show -z+1 = -(z-1) by ring,norm_neg]
    have b : 1 ≤ ‖(-z)^3-3*(-z)+2‖ := by
      rwa [show (-z)^3-3*(-z)+2 = -(z^3-3*z-2) by ring,norm_neg]
    simpa only [neg_sq] using half (-z) a b

/-- No outward crossing of the residual-one boundary. -/
theorem inward (k v slope : ℝ) (hk : 9/2 ≤ k) (hv : v < 9/2)
    (d : slope ≤ -k+v) : slope < 0 := by linarith

theorem work (v L W : ℝ) (h : W ≤ 2*(2*v/9)*L) : W ≤ 4*v*L/9 := by linarith

theorem cost (T W loss : ℝ) (ht : 0 < T) (h : 1 ≤ T*loss)
    (e : 2*loss ≤ W) : 2/T ≤ W := by
  rw [div_le_iff₀ ht]
  linarith [mul_le_mul_of_nonneg_left e ht.le]

end DeepThought.WriteBound

namespace DeepThought.WriteBound

theorem fast (z c : ℂ) (hz : ‖z‖ ≤ 1/2) (hc : ‖c‖ ≤ 4) :
    ‖3*(z^2-1)‖ * ‖z^3-3*z-c‖ ≤ 675/32 := by
  have a : ‖3*(z^2-1)‖ ≤ 15/4 := by
    rw [norm_mul,Complex.norm_ofNat]
    have h := norm_sub_le (z^2) 1
    rw [norm_pow,norm_one] at h
    nlinarith [norm_nonneg z]
  have b : ‖z^3-3*z-c‖ ≤ 45/8 := by
    have h := norm_sub_le (z^3) (3*z)
    rw [norm_pow,norm_mul,Complex.norm_ofNat] at h
    have e := pow_le_pow_left₀ (norm_nonneg z) hz 3
    linarith [norm_sub_le (z^3-3*z) c]
  exact (mul_le_mul a b (norm_nonneg _) (by norm_num)).trans (by norm_num)

end DeepThought.WriteBound
