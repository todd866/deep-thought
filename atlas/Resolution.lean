import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DeepThought.Resolution
open Finset

theorem squares (n : ℕ) :
    6 * (∑ i ∈ range n, (i+1)^2) = n*(n+1)*(2*n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    ring

/-- Greedy deletion removes at most 2^(6k) sign words per centre. -/
theorem ball (k : ℕ) :
    (∑ i ∈ range (k+1), (8*k).choose i) ≤ 2^(6*k) := by
  let f (i : ℕ) := 1^i * 2^(8*k-i) * (8*k).choose i
  have total : (∑ i ∈ range (8*k+1), f i) = 3^(8*k) := by
    exact (add_pow 1 2 (8*k)).symm
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^(7*k) by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range (k+1), f i := by
      refine sum_le_sum fun i hi => ?_
      simp only [f,one_pow,one_mul]
      have := mem_range.mp hi
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ ∑ i ∈ range (8*k+1), f i :=
      sum_le_sum_of_subset (range_mono (by omega))
    _ = 3^(8*k) := total
    _ ≤ 2^(7*k)*2^(6*k) := by
      rw [← pow_add,show 7*k+6*k = 13*k by omega,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide : 3^8 ≤ 2^13) _

theorem messages (k count : ℕ) (cover : 2^(8*k) ≤ count*2^(6*k)) :
    2^(2*k) ≤ count := by
  rw [show 8*k = 2*k+6*k by omega,pow_add] at cover
  exact le_of_mul_le_mul_right cover (by positivity)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Squared amplitude a², n modes, h sign disagreements, noise radius δ. -/
theorem separation (a n h δ : K) (hn : 0 < n) (ha : 0 < a)
    (dist : n < 8*h) (budget : (3*n*δ)^2 ≤ n^3*a^2) :
    (2*δ)^2 < 4*h*a^2 := by
  apply lt_of_mul_lt_mul_left _ (sq_nonneg n)
  linarith [mul_lt_mul_of_pos_right dist (show 0 < n^2*a^2 by positivity),
    show 0 < n^3*a^2 by positivity]

omit [IsStrictOrderedRing K] in
/-- One sign flip is hidden by erasing the differing coordinate. -/
theorem midpoint (a δ : K) (ha : |a| ≤ δ) :
    |0-a| ≤ δ ∧ |0-(-a)| ≤ δ := by simpa using ha

end DeepThought.Resolution
