import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DeepThought.FoldReadout
open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Refining a bin increases squared gain by an exact density contrast. -/
theorem refineBin (p q a b : K) (ha : 0 < a) (hb : 0 < b) :
    p^2/a + q^2/b - (p+q)^2/(a+b) = (p*b-q*a)^2/(a*b*(a+b)) := by
  field_simp
  ring

theorem unchanged (p q a b : K) (ha : 0 < a) (hb : 0 < b) :
    p^2/a + q^2/b = (p+q)^2/(a+b) ↔ p/a = q/b := by
  rw [← sub_eq_zero, refineBin p q a b ha hb, div_eq_zero_iff,
    div_eq_div_iff ha.ne' hb.ne']
  simp [show a*b*(a+b) ≠ 0 by positivity, sub_eq_zero]

/-- Input interval [r/2,r] maps to [(r/2)²,r²]. -/
theorem shell (r : K) (hr : r ≠ 0) :
    (r-r/2)^2/(r^2-(r/2)^2) = 1/3 := by
  have h : r^2-(r/2)^2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hr]
  field_simp
  ring

def gain (n : ℕ) : K :=
  ((1/(2:K)^n)^2 / (1/(2:K)^n)^2) +
  ∑ i ∈ range n, let r := 1/(2:K)^i; (r-r/2)^2/(r^2-(r/2)^2)

theorem exactGain (n : ℕ) : gain n = 1+(n:K)/3 := by
  unfold gain
  rw [div_self (by positivity)]
  have h (i : ℕ) := shell (1/(2:K)^i) (by positivity)
  simp only [h, sum_const,card_range,nsmul_eq_mul]
  ring

theorem increment (n : ℕ) : (gain (n+1) : K) = gain n + 1/3 := by
  rw [exactGain,exactGain,Nat.cast_succ]
  ring

end DeepThought.FoldReadout
