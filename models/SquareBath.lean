import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra of a reversible gate built by changing coordinates on each sphere. -/
namespace DeepThought.SquareBath
noncomputable section
variable {E : Type}

def gate (c : (E × E) ≃ (E × E)) (p : E × E) :=
  c (Prod.swap (c.symm p))

theorem involution (c : (E × E) ≃ (E × E)) (p : E × E) :
    gate c (gate c p) = p := by
  simp [gate]

theorem quiet (c : (E × E) ≃ (E × E)) (x o : E)
    (fixed : c (x,o) = (x,o)) : gate c (x,o) = c (o,x) := by
  have h := congrArg c.symm fixed
  rw [c.symm_apply_apply] at h
  unfold gate
  rw [← h]
  rfl

theorem budget (c : (E × E) ≃ (E × E)) (q : E → ℝ)
    (pres : ∀ z, q (c z).1 + q (c z).2 = q z.1 + q z.2) (p : E × E) :
    q (gate c p).1 + q (gate c p).2 = q p.1 + q p.2 := by
  have h := pres (c.symm p)
  rw [c.apply_symm_apply] at h
  unfold gate
  rw [pres, h]
  exact add_comm _ _

theorem input (u x y b : ℝ) (hu : 0 ≤ u) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : x ≤ (1+u)/2)
    (eq : x^2+y^2 = 1) (eb : u^2+b^2 = 1) : b ≤ 2*y := by
  have hu1 : u ≤ 1 := by nlinarith [sq_nonneg b]
  have hx1 : x ≤ 1 := by linarith
  have h1 : b^2 ≤ 2*(1-u) := by nlinarith [sq_nonneg (1-u)]
  have h2 : 1-x ≤ y^2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < b+2*y by linarith)]

theorem echo (x u b z : ℝ) (small : x ≤ 1/2) (hu : 0 ≤ u)
    (hb : 0 ≤ b) (eq : u^2+b^2 = 1)
    (lower : u-(1-u)/2 ≤ x) (out : b-(1-b)/2 ≤ z) :
    3/5 < z := by
  have h : u ≤ 2/3 := by linarith
  have k : 11/15 < b := by
    by_contra! bad
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2/3+u by linarith),
      mul_nonneg (sub_nonneg.mpr bad) (show 0 ≤ 11/15+b by linarith)]
  linarith

end
end DeepThought.SquareBath
