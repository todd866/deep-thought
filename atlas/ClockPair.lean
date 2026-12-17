import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepThought.ClockPair
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def shape (a : K) := a + 1/a
def mode (a q u : K) : Prop := u^2 - shape a*u + (1-q) = 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dual (a q u : K) : mode (1/a) q u ↔ mode a q u := by
  simp only [mode,shape,one_div,inv_inv,add_comm (a⁻¹) a]

theorem classify (a b : K) (ha : 0 < a) (hb : 0 < b)
    (same : shape a = shape b) : a = b ∨ a*b = 1 := by
  unfold shape at same
  field_simp at same
  have h : (a-b)*(a*b-1) = 0 := by linarith
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

/-- The same squared frequency ratio k across two environments fixes
the square of the normalised mode independently of the instrument. -/
theorem eliminate (a q r u k : K) (h : mode a q u) (g : mode a r (k*u)) :
    (k^2-k)*u^2 = k*(1-q)-(1-r) := by
  unfold mode at *
  linear_combination g - k*h

theorem pair (a b q r u v k : K) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) (change : q ≠ r)
    (h : mode a q u) (g : mode a r (k*u))
    (i : mode b q v) (j : mode b r (k*v)) : a = b ∨ a*b = 1 := by
  have ne : k ≠ 1 := by
    intro e
    rw [e,one_mul] at g
    unfold mode at h g
    exact change (by linarith)
  have f : k^2-k ≠ 0 := by
    rw [show k^2-k = k*(k-1) by ring]
    exact mul_ne_zero hk.ne' (sub_ne_zero.mpr ne)
  have sq := mul_left_cancel₀ f ((eliminate _ _ _ _ _ h g).trans
    (eliminate _ _ _ _ _ i j).symm)
  have uv : u = v := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (show u+v ≠ 0 by linarith)
    linarith
  subst v
  apply classify a b ha hb
  unfold mode at h i
  exact mul_right_cancel₀ hu.ne' (by linarith)

/-- Product of the two distinct normalised modes forgets the instrument. -/
theorem product (a q u v : K) (h : mode a q u) (g : mode a q v)
    (distinct : u ≠ v) : u*v = 1-q := by
  unfold mode at *
  apply mul_left_cancel₀ (sub_ne_zero.mpr distinct)
  linear_combination v*h - u*g

/-- The two modes of even one device cannot both rescale alike. -/
theorem internal (a q r u v k : K) (ha : 0 < a) (hk : 0 < k)
    (different : u ≠ v) (h : mode a q u) (i : mode a q v)
    (g : mode a r (k*u)) (j : mode a r (k*v)) : q = r := by
  have sep : k*u ≠ k*v := fun e => different (mul_left_cancel₀ hk.ne' e)
  have sum (x y s : K) (l : mode a s x) (m : mode a s y) (ne : x ≠ y) :
      x+y = shape a := by
    unfold mode at l m
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination l-m
  have pos : 0 < shape a := add_pos ha (div_pos one_pos ha)
  have eq := sum _ _ _ g j sep
  rw [← mul_add,sum _ _ _ h i different] at eq
  have one : k = 1 := mul_right_cancel₀ pos.ne' (by rw [eq,one_mul])
  rw [one,one_mul] at g
  unfold mode at h g
  linarith

end DeepThought.ClockPair
