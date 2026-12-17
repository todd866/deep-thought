import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic

namespace DeepThought.PairReader
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Real part of the fundamental squared times the conjugate harmonic. -/
def score (x y p q : K) := (x^2-y^2)*p + 2*x*y*q

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rotate (x y p q c s : K) (unit : c^2+s^2 = 1) :
    score (c*x-s*y) (s*x+c*y) ((c^2-s^2)*p-2*c*s*q) (2*c*s*p+(c^2-s^2)*q)
    = score x y p q := by
  calc
    _ = (c^2+s^2)^2 * score x y p q := by unfold score; ring
    _ = _ := by rw [unit]; ring

/-- After aligning the observed fundamental, the true pair is
(a(c+is), a(c+is)^2). A wrong or tied real harmonic p costs at least 7/16. -/
theorem wrong (a c s r p q : K) (unit : c^2+s^2 = 1) (ha : 0 ≤ a) (hp : p ≤ 0) :
    7*a^2 ≤ 16*((r-a*c)^2+(a*s)^2+(p-a*(c^2-s^2))^2+(q-2*a*c*s)^2) := by
  rw [show c^2-s^2 = 1-2*s^2 by linarith]
  by_cases h : 0 ≤ 1-2*s^2
  · have b := mul_nonpos_of_nonpos_of_nonneg hp (mul_nonneg ha h)
    linarith [sq_nonneg (r-a*c),sq_nonneg (q-2*a*c*s),sq_nonneg p,
      sq_nonneg (a*(8*s^2-3))]
  · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (le_of_not_ge h),
      sq_nonneg (p-a*(1-2*s^2)),sq_nonneg (r-a*c),sq_nonneg (q-2*a*c*s),sq_nonneg a]

theorem sharp (a c s : K) (hc : c^2 = 5/8) (hs : s^2 = 3/8) :
    16*((a*s)^2+(0-a*(c^2-s^2))^2) = 7*a^2 := by
  rw [mul_pow, hc, hs]
  ring

end DeepThought.PairReader
