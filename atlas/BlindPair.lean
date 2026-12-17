import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace DeepThought.BlindPair

/-- Omitting two coordinates with nonzero determinant kills every
nonconstant character of the two-dimensional lattice. -/
theorem invisible (a b c d p q : ℤ) (det : a*d ≠ b*c)
    (x : a*p+b*q = 0) (y : c*p+d*q = 0) : p = 0 ∧ q = 0 := by
  have h := sub_ne_zero.mpr det
  constructor
  · apply (mul_eq_zero.mp (show (a*d-b*c)*p = 0 by
      linear_combination d*x - b*y)).resolve_left h
  · apply (mul_eq_zero.mp (show (a*d-b*c)*q = 0 by
      linear_combination a*y - c*x)).resolve_left h

/-- The distinct integer pairs counted in a packet have distinct images. -/
theorem separate (a b c d p q r s : ℤ) (det : a*d ≠ b*c)
    (x : a*p+b*q = a*r+b*s) (y : c*p+d*q = c*r+d*s) : p = r ∧ q = s := by
  obtain ⟨u,v⟩ := invisible a b c d (p-r) (q-s) det (by linarith) (by linarith)
  exact ⟨sub_eq_zero.mp u,sub_eq_zero.mp v⟩

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A positive quadrant of the two Fejer triangles. -/
theorem triangle (p q N ε : K) (hn : 0 < N) (he : 0 ≤ ε)
    (hp : 2*p ≤ N) (hq : 2*q ≤ N) :
    ε/4 ≤ ε*(1-p/N)*(1-q/N) := by
  have a : 1/2 ≤ 1-p/N := by linarith [(div_le_iff₀ hn).mpr (show p ≤ 1/2*N by linarith)]
  have b : 1/2 ≤ 1-q/N := by linarith [(div_le_iff₀ hn).mpr (show q ≤ 1/2*N by linarith)]
  have t := mul_le_mul a b (by linarith : (0:K) ≤ 1/2) (by linarith)
  linarith [mul_le_mul_of_nonneg_left t he]

/-- Even vanishing mixing weight 1/m at bandwidth 2m⁴ defeats
any fixed linear spectral budget as m grows. -/
theorem escape (m D C : K) (hm : 0 < m) (large : 16*C*D < m^2) :
    C*(D*m^4) < (m^4)^2*((1/m)/4)^2 := by
  have eq : (m^4)^2*((1/m)/4)^2 = m^6/16 := by field_simp; ring
  rw [eq]
  linarith [mul_lt_mul_of_pos_right large (show 0 < m^4 by positivity)]

end DeepThought.BlindPair
