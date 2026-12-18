import Mathlib

namespace DeepThought.TreePhase

/-- Three projections corresponding to cube-root directions. -/
theorem rotate (x y r : ℝ) (p q s : ℝ)
    (hp : 3*p = 1 + 2*r*x)
    (hq : 3*q = 1 + r*(-x + Real.sqrt 3*y))
    (hs : 3*s = 1 + r*(-x - Real.sqrt 3*y)) :
    p+q+s = 1 ∧ p-(q+s)/2 = r*x ∧ Real.sqrt 3*(q-s)/2 = r*y := by
  have sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by linarith, by linarith, ?_⟩
  linear_combination Real.sqrt 3 / 6 * hq - Real.sqrt 3 / 6 * hs + r*y/3 * sq

theorem reserve (x r : ℝ) (hx : -1 ≤ x) (hr : 0 ≤ r) (cap : r ≤ 1/2) :
    0 ≤ (1-2*r)/3 ∧ (1-2*r)/3 ≤ (1+2*r*x)/3 := by
  constructor <;> nlinarith

/-- The smallest branch factor telescopes with the next level. -/
theorem pathStep (b : ℝ) (hb : 0 < b) :
    (1-2/(3*b+2))/3 * (1/b) = 1/(3*b+2) ∧
    (1-2/(3*b+2))/3 * (2/b) = 2/(3*b+2) := by
  constructor <;> field_simp <;> ring

/-- Along any path, ancestor retention times local gain depends
only on the initial denominator. -/
theorem pathGain (k : ℕ) (b : ℕ → ℝ) (pos : ∀ i, 0 < b i)
    (rule : ∀ i < k, b i = 3*b (i+1)+2) :
    (∏ i ∈ Finset.range k, (1-2/b i)/3) * (1/b k) = 1/b 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (pathStep (b (k+1)) (pos (k+1))).1
    rw [← rule k (by omega)] at h
    rw [Finset.prod_range_succ, mul_assoc, h]
    exact ih (fun i hi => rule i (by omega))

end DeepThought.TreePhase
