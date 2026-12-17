import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

namespace DeepThought.SquareParityDual

/-- A finite linear combination of features has the corresponding expectation. -/
theorem expand {I J : Type} (s : Finset I) (t : Finset J)
    (p : I → ℝ) (c : J → ℝ) (f : J → I → ℝ) :
    ∑ i ∈ s, p i * (∑ j ∈ t, c j * f j i) =
    ∑ j ∈ t, c j * (∑ i ∈ s, p i * f j i) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact mul_left_comm _ _ _

/-- A majorant tight on the candidate's support proves optimality among
all competitors matching its feature moments. Use negative payoff for minima. -/
theorem optimal {I J : Type} (s : Finset I) (t : Finset J)
    (p q g : I → ℝ) (c : J → ℝ) (f : J → I → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ p i)
    (matchMom : ∀ j ∈ t, ∑ i ∈ s, p i * f j i = ∑ i ∈ s, q i * f j i)
    (bound : ∀ i ∈ s, g i ≤ ∑ j ∈ t, c j * f j i)
    (tight : ∀ i ∈ s, q i ≠ 0 → g i = ∑ j ∈ t, c j * f j i) :
    ∑ i ∈ s, p i * g i ≤ ∑ i ∈ s, q i * g i := by
  calc
    _ ≤ ∑ i ∈ s, p i * (∑ j ∈ t, c j * f j i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (bound i hi) (pos i hi)
    _ = ∑ i ∈ s, q i * (∑ j ∈ t, c j * f j i) := by
      rw [expand s t p c f, expand s t q c f]
      exact Finset.sum_congr rfl fun j hj => congrArg (c j * ·) (matchMom j hj)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : q i = 0
      · simp [h]
      · rw [tight i hi h]

end DeepThought.SquareParityDual
