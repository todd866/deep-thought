import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DeepThought.AdaptivePhase
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A shell above r has squared measurement mass at most 2Cr.
Weighting its Fourier coefficients by inverse frequency costs at most 2C/r. -/
theorem shell (r C mass : K) (hr : 0 < r) (h : mass ≤ 2*C*r) :
    mass/r^2 ≤ 2*C/r := by
  apply (div_le_div_iff₀ (by positivity) hr).mpr
  linarith [mul_le_mul_of_nonneg_right h hr.le]

theorem tail (r C : K) (hr : 0 < r) (n : ℕ) (a : ℕ → K)
    (h : ∀ i < n, a i ≤ 2*C/(2^i*r)) :
    (∑ i ∈ range n, a i) + 4*C/(2^n*r) ≤ 4*C/r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have prev := ih (fun i hi => h i (by omega))
    have e : 4*C/(2^(n+1)*r) + 2*C/(2^n*r) = 4*C/(2^n*r) := by
      rw [pow_succ]
      field_simp
      ring
    linarith [h n (by omega)]

theorem high {I : Type} (s : Finset I) (w u : I → K) (r C B : K)
    (mass : (∑ i ∈ s, (w i)^2) ≤ 4*C/r)
    (energy : (∑ i ∈ s, (u i)^2) ≤ B^2) :
    (∑ i ∈ s, w i*u i)^2 ≤ 4*C/r*B^2 := by
  have z : 0 ≤ ∑ i ∈ s, (w i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  exact (sum_mul_sq_le_sq_mul_sq s w u).trans
    (mul_le_mul mass energy (sum_nonneg fun _ _ => sq_nonneg _) (z.trans mass))

/-- R=B/A is allowed to depend on the spatial site. -/
theorem maximal (A B C x y : K) (ha : 0 < A) (hb : A ≤ B)
    (lo : x^2 ≤ C*(B/A)*A^2)
    (hi : y^2 ≤ 4*C/(B/A)*B^2) :
    (x+y)^2 ≤ 9*C*A*B := by
  have bp := ha.trans_le hb
  have e : C*(B/A)*A^2 = C*A*B := by field_simp
  have f : 4*C/(B/A)*B^2 = 4*C*A*B := by field_simp
  rw [e] at lo
  rw [f] at hi
  linarith [sq_nonneg (2*x-y)]

end DeepThought.AdaptivePhase

namespace DeepThought.AdaptivePhase
/-- At R=2n, the full square of integer pairs [-n,n]² is in the
two-coordinate ball. Its size beats every proposed linear constant. -/
theorem twoLocks (C : ℕ) :
    ∃ n : ℕ, 0 < n ∧ C*(2*n) < (2*n+1)^2 := by
  refine ⟨C+1, by omega, ?_⟩
  nlinarith

theorem oneLock (R : ℕ) (hr : 1 ≤ R) : 2*R+1 ≤ 3*R := by omega

end DeepThought.AdaptivePhase
