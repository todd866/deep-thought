import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepThought.SegmentBudget

/-- Pair estimate: `2|ab| ≤ a² + b² ≤ D`, scaled by `Ω ≥ 0`. -/
theorem pair_budget_align (a b D Ω : ℝ) (h : a ^ 2 + b ^ 2 ≤ D) (hΩ : Ω ≥ 0) :
    2 * |a * b| * Ω ≤ D * Ω := by
  have hs : (0:ℝ) ≤ (|a| - |b|) ^ 2 := sq_nonneg _
  have h2 : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_abs a, sq_abs b]
  calc
    2 * |a * b| * Ω ≤ (a ^ 2 + b ^ 2) * Ω := mul_le_mul_of_nonneg_right h2 hΩ
    _ ≤ D * Ω := mul_le_mul_of_nonneg_right h hΩ

/-- X,Y are weighted longitudinal and transverse integrals. U,V bound
their normalized weights separately. -/
theorem segment_bound (q X Y L Z U V : ℝ) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hU : 0 ≤ U)
    (hq : q ≤ 3/4 * Real.sqrt (X*Y))
    (hx : X ≤ L^2*Z*U/15) (hy : Y ≤ 4*L^2*Z*V/15) :
    q ≤ (L^2*Real.sqrt (U*V)/10)*Z := by
  have hXY := mul_le_mul hx hy hY (by positivity)
  rw [show L^2*Z*U/15 * (4*L^2*Z*V/15) = (2*(L^2*Z)/15)^2 * (U*V) by ring] at hXY
  have hs := Real.sqrt_le_sqrt hXY
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hs
  linarith

/-- Weighted Young inequality, equality when |b| = 2|a|. -/
theorem anisotropic (a b : ℝ) : 4*|a*b| ≤ 4*a^2+b^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (2*|a|-|b|), sq_abs a, sq_abs b]

/-- Pointwise absorption: `q ≤ c·Z` and `c ≤ v` give `q - v·Z ≤ 0`. -/
theorem absorb_sub_nonpos (q v c Z : ℝ) (hZ : Z ≥ 0)
    (hq : q ≤ c * Z) (hcv : c ≤ v) : q - v * Z ≤ 0 :=
  sub_nonpos.mpr (hq.trans (mul_le_mul_of_nonneg_right hcv hZ))

/-- Integrated absorption: the summed remainder is nonpositive. -/
theorem absorb_sum_nonpos {ι : Type*} (s : Finset ι) (q v c Z : ι → ℝ)
    (hZ : ∀ i ∈ s, 0 ≤ Z i)
    (hq : ∀ i ∈ s, q i ≤ c i * Z i) (hcv : ∀ i ∈ s, c i ≤ v i) :
    (∑ i ∈ s, (q i - v i * Z i)) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i hi
  exact absorb_sub_nonpos (q i) (v i) (c i) (Z i) (hZ i hi) (hq i hi) (hcv i hi)

end DeepThought.SegmentBudget
