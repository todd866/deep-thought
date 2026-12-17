import ObserverFrame

namespace DeepThought.ObserverProjection
open Finset

-- Orient the row toward the violated upper face. x is the current
-- coefficient error from a feasible prefix, a is the positive step.
theorem descent {n : ℕ} (x row : Fin n → ℝ) (a δ : ℝ)
    (ha : 0 ≤ a) (energy : ∑ i, row i ^ 2 ≤ n)
    (gap : δ ≤ a * ∑ i, row i ^ 2)
    (pos : 0 ≤ δ)
    (witness : a * ∑ i, row i ^ 2 ≤ ∑ i, row i * x i) :
    δ^2 ≤ n * ((∑ i, x i ^ 2) - ∑ i, (x i - a * row i)^2) := by
  have drop : a^2 * (∑ i, row i ^ 2) ≤
      (∑ i, x i ^ 2) - ∑ i, (x i - a * row i)^2 := by
    simp_rw [show ∀ i, (x i - a*row i)^2 =
      x i ^ 2 - (2*a)*(row i*x i) + a^2 * row i ^ 2 from fun i => by ring]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left witness ha]
  calc
    δ^2 ≤ (a * ∑ i, row i ^ 2)^2 := pow_le_pow_left₀ pos gap _
    _ = (∑ i, row i ^ 2) * (a^2 * ∑ i, row i ^ 2) := by ring
    _ ≤ _ := mul_le_mul energy drop (by positivity) (by positivity)

theorem steps (V : ℕ → ℝ) (δ N : ℝ) (k : ℕ)
    (h : ∀ i < k, δ^2 ≤ N * (V i - V (i+1))) :
    k * δ^2 ≤ N * (V 0 - V k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have p := ih (fun i hi => h i (by omega))
    rw [Nat.cast_succ]
    linarith [h k (by omega)]

end DeepThought.ObserverProjection
