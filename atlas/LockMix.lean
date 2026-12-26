import Mathlib
namespace DeepThought.LockMix
open Finset

-- w d is the frequency per tick of visits using d extra loops.
theorem rigid (m : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (sat : ∑ i ∈ range (m+1), (i:ℝ)*w i =
      m * ∑ i ∈ range (m+1), w i) (j : ℕ) (hj : j < m) : w j = 0 := by
  have h : ∑ i ∈ range (m+1), ((m:ℝ)-i)*w i = 0 := by
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, sat, sub_self]
  have hn : ∀ i ∈ range (m+1), 0 ≤ ((m:ℝ)-i)*w i := by
    intro i hi
    rw [mem_range] at hi
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ hi)) (hw i)
  have hz := (sum_eq_zero_iff_of_nonneg hn).mp h j (mem_range.mpr (by omega))
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt (sub_pos.mpr (by exact_mod_cast hj)))

theorem adjacent (a b : ℝ) (m : ℕ) (lo : m*b < a) (hi : a < (m+1)*b) :
    0 < (m+1)*b-a ∧ 0 < a-m*b ∧
    ((m+1)*b-a) + (a-m*b) = b ∧
    m*((m+1)*b-a) + (m+1)*(a-m*b) = a := by
  exact ⟨sub_pos.mpr hi, sub_pos.mpr lo, by ring, by ring⟩

theorem widen (b : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    b/4 + b/2 + b/4 = b ∧
    ((m-1 : ℕ):ℝ)*(b/4) + m*(b/2) + (m+1)*(b/4) = m*b := by
  rw [Nat.cast_sub hm]
  push_cast
  constructor <;> ring

theorem noPeriod (n d : ℕ) (a : d ∣ n) (b : d ∣ n+1) : d = 1 := by
  have h := Nat.dvd_sub b a
  exact Nat.eq_one_of_dvd_one (by simpa using h)

theorem phaseAdvance {X : Type*} (d : ℕ) (f : X → X) (c : X → ZMod d)
    (h : ∀ x, c (f x) = c x + 1) (x : X) (n : ℕ) :
    c (f^[n] x) = c x + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', h, ih, Nat.cast_succ, add_assoc]
end DeepThought.LockMix
