import GradientBudget

namespace DeepThought.CurvatureBand
open Real Finset
noncomputable section

theorem entropyPoint {x : ℝ} (p : 0 < x) :
    x*log x - x + 1 ≤ (x-1)^2 := by
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos p) p.le]

/-- Positive-frequency powers indexed from zero. -/
theorem spectral (N m : ℕ) (w : ℕ → ℝ) (p : ∀ j, 0 ≤ w j)
    (e D : ℝ) (le : m ≤ N) (quiet : ∀ j < m, w j ≤ e^2)
    (energy : ∑ j ∈ range N, ((j:ℝ)+1)^2 * w j ≤ D) :
    ∑ j ∈ range N, w j ≤ m*e^2 + D/((m:ℝ)+1)^2 := by
  have one (j : ℕ) :
      w j ≤ (if j < m then e^2 else 0) + (((j:ℝ)+1)^2 * w j)/((m:ℝ)+1)^2 := by
    split
    · exact (quiet j (by assumption)).trans (le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (sq_nonneg _) (p j)) (sq_nonneg _)))
    · rw [zero_add, le_div_iff₀ (by positivity), mul_comm (w j)]
      have a : (m:ℝ) ≤ j := by exact_mod_cast (show m ≤ j by omega)
      exact mul_le_mul_of_nonneg_right (by nlinarith) (p j)
  have h := sum_le_sum (s := range N) (fun j _ => one j)
  have eq : (range N).filter (fun j => j < m) = range m := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [sum_add_distrib, ← sum_div, ← sum_filter, eq, sum_const, card_range,
    nsmul_eq_mul] at h
  exact h.trans (add_le_add_right (div_le_div_of_nonneg_right energy (sq_nonneg _)) _)

/-- Real and imaginary components of the signed polynomial doubling step. -/
theorem doubleEnergy (a b c d x y : ℝ) (unit : x^2+y^2=1) :
    (a+(x*c-y*d))^2 + (b+(x*d+y*c))^2 +
    (a-(x*c-y*d))^2 + (b-(x*d+y*c))^2 =
    2*(a^2+b^2+c^2+d^2) := by
  linear_combination 2*(c^2+d^2)*unit

theorem scale (n e : ℝ) (p : 0 < n) (budget : n^3*e^2 ≤ 1) :
    n*e^2 ≤ 1/n^2 := by
  rw [le_div_iff₀ (by positivity)]
  linarith

end
end DeepThought.CurvatureBand
