import Mathlib
namespace DeepThought.PairCorrection

/-- The square-root penalty for one pair is bounded by the fixed weighted mean. -/
theorem weighted (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a*b) ≤ a/4 + b := by
  rw [Real.sqrt_mul ha]
  nlinarith [sq_nonneg (Real.sqrt a - 2*Real.sqrt b),Real.sq_sqrt ha,Real.sq_sqrt hb]

/-- The supplied biseparability inequality uses arithmetic means on the remaining pairs. -/
theorem corrected (F a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (bound : F - 1/2 ≤ Real.sqrt (a*b) - (a+b)/2) :
    F + a/4 - b/2 ≤ 1/2 := by
  linarith [weighted a b ha hb]

theorem excludes (F a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cert : 1/2 < F + a/4 - b/2) :
    ¬ (F - 1/2 ≤ Real.sqrt (a*b) - (a+b)/2) :=
  fun h => (not_lt_of_ge (corrected F a b ha hb h)) cert
end DeepThought.PairCorrection
