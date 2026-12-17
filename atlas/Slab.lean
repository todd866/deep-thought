import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DeepThought.Slab
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- After removing the positive exponential, the comparison operator
on either outer barrier is nonnegative for either sign of the drift. -/
theorem outer (ν l b : K) (hl : 0 ≤ l) (hb : |b| ≤ 1) :
    0 ≤ l*(1+ν*l) + b*l - ν*l^2 := by
  linarith [mul_nonneg hl (show 0 ≤ 1+b by linarith [neg_le_abs b])]

theorem exponent (ν t d : K) (hn : 0 < ν) (ht : t ≤ 1) (hd : 5/4 ≤ d) :
    (1/(8*ν))*((1+ν*(1/(8*ν)))*t-d) ≤ -(1/(64*ν)) := by
  have h : ν*(1/(8*ν)) = 1/8 := by field_simp
  rw [h]
  field_simp
  linarith

theorem initial (z s a : K) (hs : |s| ≤ 1) (ha : 0 ≤ a) (hu : a ≤ 1)
    (plateau : |z| ≤ 1/5 → a = 1) : s - 25*z^2 ≤ a*s := by
  by_cases h : |z| ≤ 1/5
  · rw [plateau h,one_mul]
    linarith [sq_nonneg z]
  have hz : 1 < 25*z^2 := by
    rw [← sq_abs]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left (le_trans (le_abs_self s) hs)
    (show 0 ≤ 1-a by linarith)]

theorem side (z s ν t : K) (hs : s ≤ 1) (hn : 0 ≤ ν) (ht : 0 ≤ t)
    (hz : |z| = 1/2) : s-25*z^2-351*ν*t ≤ -1 := by
  rw [← sq_abs,hz]
  linarith [mul_nonneg hn ht]

/-- s = sin y, g = squared spatial gradient of z, b = L z.
The last term pays for the parabolic error on the moving strip. -/
theorem inner (ν z s g b : K) (hn : 0 ≤ ν) (hz : |z| ≤ 1/2)
    (hs : s ≤ 1) (hg : g ≤ 5) (hb : |b| ≤ 4*ν) :
    ν*s - 25*(2*z*b-2*ν*g) - 351*ν ≤ 0 := by
  have h := mul_le_mul hz hb (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  linarith [neg_le_abs (z*b), mul_le_mul_of_nonneg_left hs hn,
    mul_le_mul_of_nonneg_left hg hn]

theorem forecast (ν W guess : K) (h : 1-351*ν*2 ≤ W) :
    1-702*ν ≤ |guess-W| ∨ 1-702*ν ≤ |guess+W| := by
  by_contra! bad
  linarith [neg_le_abs (guess-W),le_abs_self (guess+W)]

end DeepThought.Slab

namespace DeepThought.Slab
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem patch (x s ν W : K) (hx : |x-2| ≤ 1/20) (hs : 49/50 ≤ s)
    (hu : s ≤ 1) (h : s-25*(x-2*s)^2-351*ν*2 ≤ W) :
    311/400-702*ν ≤ W := by
  obtain ⟨l,r⟩ := abs_le.mp hx
  have a : 0 ≤ 9/100 - (x-2*s) := by linarith
  have b : 0 ≤ 9/100 + (x-2*s) := by linarith
  linarith [mul_nonneg a b]

end DeepThought.Slab
