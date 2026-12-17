import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DeepThought.Bath
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- r is spatial frequency and a the positive inverse length of a hidden field. -/
def cost (r a u v : K) := a*(u-v)^2 + r^2/a*v^2
def weight (r a : K) := a*r^2/(a^2+r^2)

theorem split (r a u v : K) (ha : 0 < a) :
    cost r a u v = weight r a*u^2 +
      ((a^2+r^2)*v-a^2*u)^2/(a*(a^2+r^2)) := by
  unfold cost weight
  field_simp
  ring

theorem bound (r a u v : K) (ha : 0 < a) :
    weight r a*u^2 ≤ cost r a u v := by
  rw [split r a u v ha]
  exact le_add_of_nonneg_right (by positivity)

theorem attain (r a u : K) (ha : 0 < a) :
    cost r a u (a^2*u/(a^2+r^2)) = weight r a*u^2 := by
  rw [split _ _ _ _ ha, mul_div_cancel₀ _ (by positivity : a^2+r^2 ≠ 0)]
  simp

theorem nearby (r a B : K) (hr : 0 < r) (ha : 0 < a) (hb : 0 < B)
    (lo : r ≤ B*a) (hi : a ≤ B*r) : r/(2*B) ≤ weight r a := by
  unfold weight
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith [mul_le_mul_of_nonneg_right lo (sq_nonneg r),
    mul_le_mul_of_nonneg_right hi (show 0 ≤ r*a by positivity)]

theorem tails (r a : K) (ha : 0 < a) :
    weight r a ≤ a ∧ weight r a ≤ r^2/a := by
  unfold weight
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith [show 0 < a^3 by positivity]
  · apply (div_le_div_iff₀ (by positivity) ha).mpr
    linarith [show 0 ≤ r^4 by positivity]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Lower frequency fields sum to ≤ 2L, higher ones contribute ≤ 2r²/H.
At a geometric midpoint r² = LH the relative cost tends to zero. -/
theorem gap (L H r : K) (hh : H ≠ 0) (mid : r^2 = L*H) :
    2*L + 2*r^2/H = 4*L := by
  rw [mid]
  field_simp
  ring

end DeepThought.Bath

namespace DeepThought.Bath
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- On the band [r,2r] the mass plus both tails cost at most 11L.
A supposed L³-squared constant C then restricts the gap ratio H/L. -/
theorem packet (L H r C : K) (hl : 1 ≤ L) (hh : 0 < H) (hr : 0 < r)
    (hc : 0 ≤ C) (mid : r^2 = L*H)
    (control : r ≤ C*(1+2*L+2*(2*r)^2/H)) : H ≤ (11*C)^2*L := by
  have eq : 2*(2*r)^2/H = 8*L := by
    rw [div_eq_iff hh.ne', mul_pow, mid]
    ring
  rw [eq] at control
  have b : r ≤ 11*C*L := by linarith [mul_le_mul_of_nonneg_left hl hc]
  have h := mul_self_le_mul_self hr.le b
  apply le_of_mul_le_mul_left _ (show 0 < L by linarith)
  nlinarith

end DeepThought.Bath
