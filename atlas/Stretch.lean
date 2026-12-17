import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace DeepThought.Stretch

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Eliminate contraction speed c from the two rescaled balances. -/
theorem eliminate (q c D P ν y S : K)
    (energy : (3 - 2*q)*c = 2*ν*D)
    (curl : (2*q - 1)*c*D + 2*ν*P = 2*y*S) :
    (3 - 2*q)*y*S = ν*((3 - 2*q)*P + (2*q - 1)*D^2) := by
  linear_combination ((2*q - 1)*D/2)*energy - ((3 - 2*q)/2)*curl

/-- Two distinct critical amplitudes cannot both fit a fixed profile. -/
theorem rigidity (q D P ν y z S : K) (hq : 1 < q) (hu : 2*q < 3)
    (hd : 0 < D) (hp : 0 ≤ P) (hv : 0 < ν)
    (a : (3 - 2*q)*y*S = ν*((3 - 2*q)*P + (2*q - 1)*D^2))
    (b : (3 - 2*q)*z*S = ν*((3 - 2*q)*P + (2*q - 1)*D^2)) :
    y = z := by
  have h : 0 < 3 - 2*q := by linarith
  have g : 0 < 2*q - 1 := by linarith
  have pos : 0 < (3 - 2*q)*y*S := by rw [a]; positivity
  have hs : S ≠ 0 := by intro e; rw [e, mul_zero] at pos; exact lt_irrefl _ pos
  exact mul_left_cancel₀ h.ne' (mul_right_cancel₀ hs (a.trans b.symm))

/-- At least one residual is large when the critical amplitude doubles. -/
theorem gap (x B : K) : B ≤ 3*|x-B| ∨ B ≤ 3*|2*x-B| := by
  by_contra! bad
  linarith [neg_le_abs (x-B), le_abs_self (2*x-B)]

theorem sharp (B : K) (h : 0 ≤ B) :
    3*|2*B/3-B| = B ∧ 3*|2*(2*B/3)-B| = B := by
  rw [abs_of_nonpos (show 2*B/3-B ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ 2*(2*B/3)-B by linarith)]
  constructor <;> linarith

end DeepThought.Stretch

namespace DeepThought.Stretch

/-- Energy and enstrophy are halved. A common positive clock rate
exists precisely when energy falls and the rate determinant vanishes. -/
theorem clock {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e z diss flux : K) (hd : 0 < diss) :
    (∃ τ : K, 0 < τ ∧ e = -diss*τ ∧ z = flux*τ) ↔
    e < 0 ∧ diss*z + flux*e = 0 := by
  constructor
  · rintro ⟨τ,h,rfl,rfl⟩
    exact ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos hd) h, by linarith⟩
  · rintro ⟨he,h⟩
    refine ⟨-e/diss, div_pos (neg_pos.mpr he) hd, ?_, ?_⟩
    · rw [← mul_div_assoc, eq_div_iff hd.ne']
      linarith
    · rw [← mul_div_assoc, eq_div_iff hd.ne']
      linarith

end DeepThought.Stretch
