import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace DeepThought.PhaseRectangle
open Finset

def total (x : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, x i

theorem shifted (x : ℕ → ℕ) (p : ℕ) (hx : ∀ i, x (i+p) = x i) (j : ℕ) :
    ∑ i ∈ range p, x (i+j) = total x p := by
  induction j with
  | zero => simp [total]
  | succ j ih =>
    have h := sum_range_succ' (fun i => x (i+j)) p
    rw [sum_range_succ, Nat.add_comm p j, hx, ih] at h
    simp only [Nat.zero_add, Nat.succ_add, Nat.add_succ] at h ⊢
    exact Nat.add_right_cancel h.symm

theorem rectangle (x : ℕ → ℕ) (p q : ℕ) (hx : ∀ i, x (i+p) = x i) :
    ∑ i ∈ range p, ∑ j ∈ range q, x (i+j) = q * total x p := by
  rw [sum_comm]
  simp only [shifted x p hx, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]

theorem stable (x y : ℕ → ℕ) (p q E : ℕ) (hx : ∀ i, x (i+p) = x i)
    (hy : ∀ i, y (i+q) = y i)
    (err : ∀ i < p, (∑ j ∈ range q, x (i+j)) ≤ (∑ j ∈ range q, y (i+j)) + E) :
    q * total x p ≤ p * total y q + p * E := by
  rw [← rectangle x p q hx, ← rectangle y q p hy, sum_comm (s := range q)]
  have h := sum_le_sum (s := range p) fun i hi => err i (mem_range.mp hi)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] at h
  simpa only [Nat.add_comm] using h

theorem exactMean (x y : ℕ → ℕ) (p q : ℕ) (hx : ∀ i, x (i+p) = x i)
    (hy : ∀ i, y (i+q) = y i)
    (same : ∀ i, i+1 < p+q → x i = y i) :
    q * total x p = p * total y q := by
  rw [← rectangle x p q hx, ← rectangle y q p hy, sum_comm (s := range q)]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [Nat.add_comm j i, same _ (by have := mem_range.mp hi; have := mem_range.mp hj; omega)]

theorem largeWindow (x : ℕ → ℕ) (p q : ℕ) (hp : 0 < p)
    (hx : ∀ i, x (i+p) = x i) (null : p ≤ 4 * total x p) :
    ∃ i < p, q ≤ 4 * ∑ j ∈ range q, x (i+j) := by
  by_contra! small
  have h := sum_lt_sum_of_nonempty (show (range p).Nonempty from ⟨0, mem_range.mpr hp⟩)
    (fun i hi => small i (mem_range.mp hi))
  rw [← mul_sum, rectangle x p q hx, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] at h
  exact (not_lt_of_ge (by nlinarith [Nat.mul_le_mul_left q null])) h

theorem high (a b q e : ℕ) (large : 5000*e < q)
    (null : q ≤ 4*a) (err : a ≤ b + 5*e) : 249*q < 1000*b := by omega

theorem low (a b q e : ℕ) (large : 5000*e < q)
    (alt : 1000*a ≤ 248*q) (err : b ≤ a + 5*e) : 1000*b < 249*q := by omega

end DeepThought.PhaseRectangle
