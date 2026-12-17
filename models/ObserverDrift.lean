import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace DeepThought.ObserverDrift

-- v and w are the past and next average velocities. a,b are reading errors.
theorem scaled (s h v w a b e d : ℝ) (hs : 0 < s) (hh : 0 ≤ h)
    (change : -d ≤ w-v ∧ w-v ≤ d) (ha : -e ≤ a ∧ a ≤ e) (hb : -e ≤ b ∧ b ≤ e)
    (safe : h*(e+d*s) < (1/2-2*e)*s) :
    -1/2 < v*s+w*h+b - (v*s+a)*(s+h)/s ∧
    v*s+w*h+b - (v*s+a)*(s+h)/s < 1/2 := by
  have hsh := mul_nonneg hs.le hh
  have pos := add_nonneg hs.le hh
  constructor <;> field_simp <;> nlinarith [mul_le_mul_of_nonneg_right change.1 hsh,
    mul_le_mul_of_nonneg_right change.2 hsh, mul_le_mul_of_nonneg_right ha.1 pos,
    mul_le_mul_of_nonneg_right ha.2 pos, mul_le_mul_of_nonneg_right hb.1 hs.le,
    mul_le_mul_of_nonneg_right hb.2 hs.le]

theorem direct (h w a b e : ℝ) (hh : 0 ≤ h) (speed : -1 ≤ w ∧ w ≤ 1)
    (ha : -e ≤ a ∧ a ≤ e) (hb : -e ≤ b ∧ b ≤ e) (safe : h < 1/2-2*e) :
    -1/2 < w*h+b-a ∧ w*h+b-a < 1/2 := by
  constructor <;> nlinarith

-- Reach the tie exactly by scaling both admissible speeds.
theorem tie (s h u v e d : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) (top : v ≤ 1)
    (span : v-u ≤ d) (prior : u*s = e) (he : 0 < e) (small : e < 1/4)
    (late : 1/2-2*e ≤ h*v) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ b-a ≤ d ∧ a*s ≤ e ∧ a*s+b*h+e = 1/2 := by
  let k := (1/2-e)/(e+h*v)
  have pos : 0 < e+h*v := by linarith
  have hk : 0 ≤ k := div_nonneg (by linarith) pos.le
  have one : k ≤ 1 := (div_le_one pos).mpr (by linarith)
  have eq : k*(e+h*v) = 1/2-e := div_mul_cancel₀ _ pos.ne'
  refine ⟨k*u, k*v, mul_nonneg hk hu, mul_le_mul_of_nonneg_left hv hk, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_of_le_one_left (hu.trans hv) one).trans top
  · nlinarith [mul_le_mul_of_nonneg_right one (sub_nonneg.mpr hv)]
  · rw [mul_assoc, prior]
    exact mul_le_of_le_one_left he.le one
  · rw [mul_assoc, prior]
    linarith

end DeepThought.ObserverDrift
