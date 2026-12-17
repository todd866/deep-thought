import ObserverCompact

namespace DeepThought.ObserverVertex
open Finset

-- Dual signs preserve cancellation between different error contributions.
theorem induced {n m : ℕ} (C : Fin n → Fin m → ℝ) (r : Fin m → ℝ) (R G : ℝ)
    (hr : ∀ j, |r j| ≤ R) (pos : 0 ≤ R)
    (gain : ∀ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
      ∑ j, |∑ i, s i * C i j| ≤ G) :
    ∑ i, |∑ j, C i j * r j| ≤ G * R := by
  let s := fun i => if 0 ≤ ∑ j, C i j * r j then (1:ℝ) else -1
  have sg : ∀ i, s i = 1 ∨ s i = -1 := by intro i; unfold s; split <;> simp
  have eq (i : Fin n) : |∑ j, C i j * r j| = s i * ∑ j, C i j * r j := by
    unfold s
    split
    · rw [abs_of_nonneg (by assumption), one_mul]
    · rw [abs_of_neg (by linarith), neg_one_mul]
  simp_rw [eq, mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right (gain s sg) pos)
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _)

end DeepThought.ObserverVertex
