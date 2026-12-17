import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepThought.SquareCoverPairs

/-- For a fair pairwise independent family, X counts hits and n is its size.
The two moment identities are explicit assumptions. -/
theorem miss_bound {ι : Type} (s : Finset ι) (w X : ι → ℝ) (n : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ w i)
    (total : ∑ i ∈ s, w i = 1)
    (first : ∑ i ∈ s, w i * X i = n/2)
    (second : ∑ i ∈ s, w i * (X i)^2 = n*(n+1)/4) :
    (∑ i ∈ s, if X i = 0 then w i else 0) * (n+1)^2 ≤ n+1 := by
  calc
    _ ≤ ∑ i ∈ s, w i * (2*X i - (n+1))^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      split
      · next h => rw [h]; exact le_of_eq (by ring)
      · rw [zero_mul]; exact mul_nonneg (pos i hi) (sq_nonneg _)
    _ = ∑ i ∈ s, (4*(w i * X i^2) - 4*(n+1)*(w i * X i) + (n+1)^2*w i) := by
      apply Finset.sum_congr rfl
      intros
      ring
    _ = n+1 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum, first, second, total]
      ring

end DeepThought.SquareCoverPairs
