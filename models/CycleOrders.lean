import TwistRecord
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Nat.Prime.Basic

/-! Squaring on the circle has nontrivial cycles of each prime length
greater than two. Different prime periods cannot share a nontrivial phase,
even after allowing one return to reverse the phase. -/

namespace DeepThought.CycleOrders
open Real Function
noncomputable section

private theorem iterated (x : Circle) (p : ℕ) :
    (fun z : Circle => z ^ 2)^[p] x = x ^ (2 ^ p : ℕ) := by
  induction p with
  | zero => simp
  | succ p ih => rw [iterate_succ_apply', ih, pow_succ (2 : ℕ) p, pow_mul]

private theorem coprime {x : Circle} {p q : ℕ} (h : p.Coprime q)
    (hx : x ^ (2 ^ p : ℕ) = x) (hy : x ^ (2 ^ q : ℕ) = x) : x = 1 := by
  have a : IsPeriodicPt (fun z : Circle => z ^ 2) p x := (iterated x p).trans hx
  have b : IsPeriodicPt (fun z : Circle => z ^ 2) q x := (iterated x q).trans hy
  have t := a.gcd b
  rw [h.gcd_eq_one] at t
  change x ^ 2 = x at t
  exact mul_left_cancel (show x * x = x * 1 by rw [← sq, t, mul_one])

theorem fixed {x : Circle} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hx : x ^ (2 ^ p : ℕ) = x) (hy : x ^ (2 ^ q : ℕ) = x) : x = 1 :=
  coprime ((Nat.coprime_primes hp hq).mpr hne) hx hy

/-- An inverted return at q gives an ordinary return at 2q.
If p = q, the phase is its own inverse and squaring sends it to 1. -/
theorem inverse {x : Circle} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p)
    (hx : x ^ (2 ^ p : ℕ) = x) (hi : x ^ (2 ^ q : ℕ) = x⁻¹) : x = 1 := by
  by_cases eq : p = q
  · subst q
    have h2 : x ^ 2 = 1 := by
      rw [sq]
      exact (congrArg (x * ·) (hx.symm.trans hi)).trans (mul_inv_cancel x)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [pow_succ', pow_mul, h2, one_pow] at hx
    exact hx.symm
  · have a := (Nat.coprime_primes hp Nat.prime_two).mpr hp2.ne'
    have b := (Nat.coprime_primes hp hq).mpr eq
    apply coprime (a.mul_right b) hx
    rw [two_mul, pow_add, pow_mul, hi, inv_pow, hi, inv_inv]

/-- One turn divided by 2^p − 1 acquires exactly one extra turn
under p squarings. The initial phase lies strictly above zero. -/
theorem exists_phase {p : ℕ} (hp2 : 2 < p) :
    ∃ x : Circle, x ≠ 1 ∧ x ^ (2 ^ p : ℕ) = x := by
  let a : ℝ := ((2 ^ p : ℕ) : ℝ)
  have ha : 4 < a := by
    unfold a
    exact_mod_cast (show 4 < (2 : ℕ) ^ p from pow_lt_pow_right₀ (show 1 < (2 : ℕ) by decide) hp2)
  have pos : 0 < a - 1 := by linarith
  have lo := div_pos Real.two_pi_pos pos
  have hi : 2 * π / (a - 1) ≤ π := by
    apply (div_le_iff₀ pos).mpr
    linarith [mul_pos (show 0 < a - 3 by linarith) Real.pi_pos]
  refine ⟨Circle.exp (2 * π / (a - 1)), ?_, ?_⟩
  · intro e
    have h := Circle.arg_eq_zero.mpr e
    rw [Circle.arg_exp (by linarith [Real.pi_pos]) hi] at h
    exact lo.ne' h
  · rw [← Circle.exp_natCast_mul, Circle.exp_eq_exp]
    refine ⟨1, ?_⟩
    rw [Int.cast_one, one_mul]
    change a * (2 * π / (a - 1)) = 2 * π / (a - 1) + 2 * π
    field_simp
    ring

end
end DeepThought.CycleOrders
