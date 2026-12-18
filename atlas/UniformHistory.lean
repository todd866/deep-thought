import Mathlib

namespace DeepThought.UniformHistory

/-- Opposite differences inside an arc shorter than half a turn cannot
differ by a nonzero integer number of turns. -/
theorem noWrap (x y : ℝ) (n : ℤ) (hx : |x| < 1/2) (hy : |y| < 1/2)
    (lift : x - y = n) : x = y := by
  obtain ⟨a,b⟩ := abs_lt.mp hx
  obtain ⟨c,d⟩ := abs_lt.mp hy
  have lo : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have hi : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  have : n = 0 := by omega
  simp [this] at lift
  linarith

/-- Any two old histories and two fresh inputs combine at the successor.
The intermediate corner first changes the history, then the input. -/
theorem spanAddition (x y z₀ z₁ z₂ r : ℝ) (n k : ℤ)
    (old : |x| < 1/2) (fresh : |y| < 1/2)
    (diam : r < 1/2) (h₀ : |z₁-z₀| ≤ r) (h₁ : |z₂-z₁| ≤ r)
    (h₂ : |z₂-z₀| ≤ r)
    (a : x - (z₁-z₀) = n) (b : y - (z₂-z₁) = k) :
    x + y ≤ r := by
  rw [noWrap _ _ _ old (h₀.trans_lt diam) a, noWrap _ _ _ fresh (h₁.trans_lt diam) b]
  linarith [(abs_le.mp h₂).2]

/-- Normalise each box side by its channel allowance and multiply by m. -/
theorem boxProduct {d : ℕ} (z : Fin d → ℝ) (pos : ∀ j, 0 < z j)
    (small : ∑ j, z j ≤ d) : ∏ j, z j ≤ 1 := by
  apply (Real.log_le_log_iff (Finset.prod_pos (fun j _ => pos j)) one_pos).mp
  rw [Real.log_prod (fun j _ => (pos j).ne'), Real.log_one]
  calc
    _ ≤ ∑ j, (z j - 1) := Finset.sum_le_sum fun j _ => Real.log_le_sub_one_of_pos (pos j)
    _ ≤ 0 := by simpa [Finset.sum_sub_distrib] using sub_nonpos.mpr small

theorem slowEdge {d m : ℕ} (hm : 0 < m) (S : ℕ → ℝ) (z : ℕ → Fin d → ℝ)
    (start : 0 ≤ S 0) (finish : S m ≤ (m : ℝ)*d)
    (step : ∀ i < m, ∑ j, z i j ≤ S (i+1) - S i)
    (pos : ∀ i < m, ∀ j, 0 < z i j) :
    ∃ i < m, ∏ j, z i j ≤ 1 := by
  suffices ∃ i < m, ∑ j, z i j ≤ d by
    obtain ⟨i, hi, h⟩ := this
    exact ⟨i, hi, boxProduct _ (pos i hi) h⟩
  by_contra! h
  have bound := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne')
    (fun i hi => (h i (Finset.mem_range.mp hi)).trans_le (step i (Finset.mem_range.mp hi)))
  rw [Finset.sum_range_sub S, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at bound
  linarith

end DeepThought.UniformHistory
