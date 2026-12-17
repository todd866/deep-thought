import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace DeepThought.PhaseSlice
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def variation (f : ℕ → K) (n : ℕ) :=
  ∑ i ∈ range n, |f (i+1) - f i|

/-- Any two entries differ by at most the variation along the chain. -/
theorem compare (f : ℕ → K) (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    f i ≤ f j + variation f n := by
  induction n generalizing i j with
  | zero =>
    simp [Nat.eq_zero_of_le_zero hi,Nat.eq_zero_of_le_zero hj,variation]
  | succ n ih =>
    have step : variation f (n+1) = variation f n + |f (n+1)-f n| :=
      sum_range_succ _ _
    rw [step]
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · rcases Nat.eq_or_lt_of_le hj with rfl | g
      · linarith [ih n n le_rfl le_rfl, abs_nonneg (f (n+1)-f n)]
      · linarith [ih n j le_rfl (Nat.le_of_lt_succ g), le_abs_self (f (n+1)-f n)]
    · rcases Nat.eq_or_lt_of_le hj with rfl | g
      · linarith [ih i n (Nat.le_of_lt_succ h) le_rfl, neg_le_abs (f (n+1)-f n)]
      · linarith [ih i j (Nat.le_of_lt_succ h) (Nat.le_of_lt_succ g),
          abs_nonneg (f (n+1)-f n)]

/-- f is the cubed speed at a spatial site. No regularity of pick is used. -/
theorem selector {X : Type} (sites : Finset X) (f : X → ℕ → K)
    (pick : X → ℕ) (n : ℕ) (valid : ∀ x ∈ sites, pick x ≤ n) :
    ((n+1 : ℕ) : K) * (∑ x ∈ sites, f x (pick x)) ≤
      ∑ x ∈ sites, ((∑ j ∈ range (n+1), f x j) +
        ((n+1 : ℕ) : K) * variation (f x) n) := by
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have h := sum_le_sum (s := range (n+1)) fun j hj =>
    compare (f x) n (pick x) j (valid x hx) (Nat.le_of_lt_succ (mem_range.mp hj))
  simpa only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] using h

end DeepThought.PhaseSlice

namespace DeepThought.PhaseSlice
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- If B bounds the joint H¹ norm, C the Sobolev constant, and P
the integrated cubed peak, these are the scalar steps after Hölder. -/
theorem budget (B C P U V W : K) (hb : 0 ≤ B)
    (hu : U ≤ B) (hv : 0 ≤ V) (hw : W ≤ B) (sob : V ≤ C*B)
    (ftc : P ≤ (U+3*W)*V^2) : P ≤ 4*C^2*B^3 := by
  have h := mul_le_mul_of_nonneg_right (show U+3*W ≤ 4*B by linarith) (sq_nonneg V)
  have g := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hv sob)
    (show 0 ≤ 4*B by linarith)
  linarith

end DeepThought.PhaseSlice

namespace DeepThought.PhaseSlice
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The local fold x ↦ x² identifies opposite branches. A second
channel εx gives a uniform lower bound on squared separation. -/
theorem unfoldPair (x y ε : K) :
    (-x)^2 = x^2 ∧
    ε^2*(x-y)^2 ≤ (x^2-y^2)^2 + (ε*x-ε*y)^2 := by
  rw [neg_sq, ← mul_sub, mul_pow]
  exact ⟨rfl, le_add_of_nonneg_left (sq_nonneg _)⟩

end DeepThought.PhaseSlice
