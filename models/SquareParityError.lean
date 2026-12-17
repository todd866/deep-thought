import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace DeepThought.SquareParityError

theorem sandwich (k : ℕ) :
    2*(k:ℝ) - (k:ℝ)^2 ≤ (↑(k%2) : ℝ) ∧ (↑(k%2) : ℝ) ≤ (k:ℝ) := by
  constructor
  · match k with
    | 0 => simp
    | 1 => norm_num
    | n+2 =>
      have hp : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
      have hm : 0 ≤ (↑((n+2)%2) : ℝ) := Nat.cast_nonneg _
      push_cast
      nlinarith
  · exact Nat.cast_le.mpr (Nat.mod_le k 2)

/-- First and second raw moments induced by 64 pairwise independent 1% errors. -/
theorem ceiling (s : Finset ℕ) (p : ℕ → ℝ) (pos : ∀ k ∈ s, 0 ≤ p k)
    (mean : ∑ k ∈ s, p k * k = 0.64)
    (second : ∑ k ∈ s, p k * (k:ℝ)^2 = 1.0432) :
    let q := ∑ k ∈ s, p k * (↑(k%2) : ℝ)
    max q (1-q) ≤ 0.7632 := by
  have lo := Finset.sum_le_sum (s := s) (fun k hk =>
    mul_le_mul_of_nonneg_left (sandwich k).1 (pos k hk))
  have hi := Finset.sum_le_sum (s := s) (fun k hk =>
    mul_le_mul_of_nonneg_left (sandwich k).2 (pos k hk))
  simp only [mul_sub, mul_left_comm (p _) (2:ℝ), Finset.sum_sub_distrib,
    ← Finset.mul_sum] at lo
  apply max_le <;> linarith

end DeepThought.SquareParityError
