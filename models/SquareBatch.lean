import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover a distance with two noisy landmarks bracketing one point. -/
namespace DeepThought.SquareBatch

private theorem upper {x z a u v e f : ℝ} (hu : abs (u - |a-z|) ≤ f)
    (hv : abs (v - |a-x|) ≤ e) : u-v ≤ |x-z| + (e+f) := by
  linarith [(abs_le.mp hu).2, (abs_le.mp hv).1, abs_sub_le a x z]

theorem landmarks {x z l r u v a b e f : ℝ}
    (left : l ≤ x+2*e) (right : x ≤ r+2*e) (he : 0 ≤ e)
    (hu : abs (u - |l-z|) ≤ f) (hv : abs (v - |r-z|) ≤ f)
    (ha : abs (a - |l-x|) ≤ e) (hb : abs (b - |r-x|) ≤ e) :
    abs (max (u-a) (v-b) - |x-z|) ≤ 5*e+f := by
  apply abs_le.mpr
  constructor
  · rcases le_total x z with h|h
    · have small : |l-x| ≤ x-l+4*e := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [(abs_le.mp hu).1, (abs_le.mp ha).2, neg_le_abs (l-z), le_max_left (u-a) (v-b)]
    · have small : |r-x| ≤ r-x+4*e := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [(abs_le.mp hv).1, (abs_le.mp hb).2, le_abs_self (r-z), le_max_right (u-a) (v-b)]
  · have h := max_le (upper hu ha) (upper hv hb)
    linarith

theorem diameter {x l r e : ℝ} (h : l ≤ r)
    (a : |x-l| ≤ |r-l| + 2*e) (b : |x-r| ≤ |r-l| + 2*e) :
    l ≤ x+2*e ∧ x ≤ r+2*e := by
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at a b
  constructor <;> linarith [(abs_le.mp a).2, (abs_le.mp b).1]

/-- If all other lines lie on the two symmetry axes, probing either
endpoint against any of those lines cannot distinguish the sign. -/
theorem incident (f : ℝ → ℝ) (t : ℝ) (axis : ℝ)
    (even : ∀ x, f (-x) = f x)
    (mirror : ∀ x, f (axis+x) = f (axis-x))
    (z : ℝ) (hz : z = 0 ∨ z = axis) :
    f ((axis+t)-z) = f ((axis-t)-z) ∧
    f (z-(axis+t)) = f (z-(axis-t)) := by
  have h : f ((axis+t)-z) = f ((axis-t)-z) := by
    rcases hz with h0|h1 <;> subst z
    · simpa using mirror t
    · rw [show axis+t-axis = t by ring, show axis-t-axis = -t by ring, even]
  refine ⟨h, ?_⟩
  rw [← neg_sub (axis+t) z, ← neg_sub (axis-t) z, even, even, h]

end DeepThought.SquareBatch
