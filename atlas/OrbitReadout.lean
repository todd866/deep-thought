import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DeepThought.OrbitReadout
open Finset

/-- One phase cell contributes at most 2^(5k) sign words per centre. -/
theorem ball (k : ℕ) :
    (∑ i ∈ range (k+1), (8*k).choose i) ≤ 2^(5*k) := by
  let f (i : ℕ) := 1^i * 4^(8*k-i) * (8*k).choose i
  have total : (∑ i ∈ range (8*k+1), f i) = 5^(8*k) := by
    exact (add_pow 1 4 (8*k)).symm
  apply le_of_mul_le_mul_left _ (show 0 < (4:ℕ)^(7*k) by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ range (k+1), f i := by
      refine sum_le_sum fun i hi => ?_
      simp only [f,one_pow,one_mul]
      have := mem_range.mp hi
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ ∑ i ∈ range (8*k+1), f i :=
      sum_le_sum_of_subset (range_mono (by omega))
    _ = 5^(8*k) := total
    _ ≤ 4^(7*k)*2^(5*k) := by
      rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add,show 2*(7*k)+5*k = 19*k by omega,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide : 5^8 ≤ 2^19) _

theorem cover {W I : Type} [DecidableEq W] (words centres : Finset W)
    (cells : Finset I) (near : W → I → Finset W) (k : ℕ)
    (covers : words ⊆ centres.biUnion fun w => cells.biUnion (near w))
    (small : ∀ w ∈ centres, ∀ i ∈ cells, (near w i).card ≤ 2^(5*k)) :
    words.card ≤ centres.card * (cells.card * 2^(5*k)) := by
  refine (card_le_card covers).trans ?_
  exact card_biUnion_le_card_mul centres _ _ fun w hw =>
    card_biUnion_le_card_mul cells _ _ (small w hw)

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- x is the signed alignment of two unit phasors. -/
theorem mismatch (a x : K) (hx : x ≤ 0) :
    2*a^2 ≤ 2*a^2*(1-x) := by
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hx]

theorem radius (n h a δ : K) (hn : 4 ≤ n) (ha : 0 < a)
    (budget : (3*n*δ)^2 ≤ n*(n+1)*(2*n+1)/6*a^2)
    (close : 2*h*a^2 ≤ (2*δ)^2) : 8*h ≤ n := by
  have hp : 0 < n := by linarith
  have bound : (n+1)*(2*n+1) ≤ 3*n^2 := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < n^2*a^2 by positivity)
  linarith [mul_le_mul_of_nonneg_right bound (show 0 ≤ n*a^2 by positivity),
    mul_le_mul_of_nonneg_right close (sq_nonneg n), show 0 < n^3*a^2 by positivity]

end DeepThought.OrbitReadout
