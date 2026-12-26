import Mathlib
namespace DeepThought.LockCapacity
open Finset Real
noncomputable section

theorem tangent (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    -(p * log p) ≤ -(p * log q) + q - p := by
  rcases hp.eq_or_lt with h|h
  · subst p
    simpa using hq.le
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq h)
  rw [Real.log_div hq.ne' h.ne'] at hlog
  have e : p * (q / p) = q := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hlog h.le]

theorem entropyBound {ι : Type*} [Fintype ι] (p q cost : ι → ℝ)
    (c t m : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (mean : ∑ i, p i * cost i = m)
    (form : ∀ i, log (q i) = c + t * cost i) :
    (∑ i, -(p i * log (p i))) ≤ -c - t*m := by
  calc
    _ ≤ ∑ i, (-c*p i - t*(p i * cost i) + q i - p i) := by
      apply sum_le_sum
      intro i _
      have h := tangent _ _ (hp i) (hq i)
      rw [form i] at h
      linarith
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum,
        ← mul_sum, mean, sp, sq]
      ring

theorem root : ∃ r : ℝ, r ∈ Set.Icc (1521379706/1000000000 : ℝ)
    (1521379707/1000000000 : ℝ) ∧ r^3-r-2 = 0 := by
  apply intermediate_value_Icc (by norm_num)
    (show Continuous (fun r : ℝ => r^3-r-2) by fun_prop).continuousOn
  norm_num [Set.mem_Icc]

theorem moment (r : ℝ) (h : r^3-r-2 = 0) :
    r + 2*r^2 + 3*r^3 = 2*(1+r+r^2+r^3) := by linarith

theorem logForm (r z : ℝ) (hr : 0 < r) (hz : 0 < z) (i : ℕ) :
    log (r^i / z) = -log z + log r * i := by
  rw [Real.log_div (by positivity) hz.ne', Real.log_pow]
  ring
end
end DeepThought.LockCapacity
