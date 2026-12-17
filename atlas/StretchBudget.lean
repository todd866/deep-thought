import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace DeepThought.StretchBudget

/-- L is log time elapsed. E is enstrophy relative to its starting value.
The blow-up rate is stated in a dimensionless squared form. -/
theorem signed_lower (E c L near far b : ℝ) (_he : 0 < E) (hc : 0 < c)
    (rate : c^2 * Real.exp L ≤ E^2)
    (balance : Real.log E = 2*(near+far)) (exterior : far ≤ b*L) :
    (1/4-b)*L + Real.log c / 2 ≤ near := by
  have h := Real.log_le_log (show 0 < c^2 * Real.exp L by positivity) rate
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

/-- A strict gap forces the signed integral above any prescribed cap. -/
theorem exceeds (c L near b cap : ℝ) (gap : b < 1/4)
    (growth : (1/4-b)*L + Real.log c / 2 ≤ near)
    (late : (cap - Real.log c / 2)/(1/4-b) < L) : cap < near := by
  have h := (div_lt_iff₀ (by linarith : 0 < 1/4-b)).mp late
  linarith

/-- If the local average has a smaller slope, blow-up cannot satisfy both bounds. -/
theorem cutoff (c L near b a d : ℝ) (gap : a+b < 1/4)
    (growth : (1/4-b)*L + Real.log c / 2 ≤ near)
    (control : near ≤ a*L + d) :
    L ≤ (d - Real.log c / 2)/(1/4-b-a) := by
  apply (le_div_iff₀ (by linarith : 0 < 1/4-b-a)).mpr
  linarith

end DeepThought.StretchBudget
