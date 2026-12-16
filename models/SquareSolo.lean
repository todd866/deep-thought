import SquareLine

/-! Uniform local replies and the shared bit that recovers cycle play. -/
namespace DeepThought.SquareSolo
open scoped RealInnerProductSpace
open SquareLocal SquareCycle Finset
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem uniform_line (x y z w : E) (a : ‖x‖ ≤ 1/4) (b : ‖y‖ ≤ 1/4)
    (c : ‖z‖ ≤ 1/4) (d : ‖w‖ ≤ 1/4) :
    ‖x+y-z-w‖^2 + ‖x-y+z-w‖^2 + ‖x-y-z+w‖^2 ≤ 1 := by
  have h := SquareLine.energy (1/4) (1/4) (1/4) (1/4) x y z w (by norm_num) a b c d
  norm_num at h
  exact h

theorem cell (x y : E) : 2 * ⟪x,y⟫ ≤ ‖x‖^2 + ‖y‖^2 := by
  have h := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at h
  linarith

theorem uniform_bound (a b : Index → Index → E)
    (rows : ∀ i, ∑ j, ‖a i j‖^2 ≤ 1) (cols : ∀ j, ∑ i, ‖b j i‖^2 ≤ 1) :
    (9 + ∑ i, ∑ j, ⟪a i j,b j i⟫)/18 ≤ 2/3 := by
  have h : 2 * (∑ i, ∑ j, ⟪a i j,b j i⟫) ≤
      (∑ i, ∑ j, ‖a i j‖^2) + (∑ j, ∑ i, ‖b j i‖^2) := by
    rw [sum_comm (f := fun j i => ‖b j i‖^2),← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_add_distrib,mul_sum]
    exact sum_le_sum fun j _ => cell _ _
  have left := sum_le_sum (s := univ) (fun i _ => rows i)
  have right := sum_le_sum (s := univ) (fun j _ => cols j)
  norm_num [Index] at left right
  linarith

def mask (i j : Index) : Bit := if j = i ∨ j = i+1 then 1 else 0

def maskedRow (i : Index) (p : Bit × Bit) (j : Index) :=
  row i p.1 j + p.2 * mask i j

def maskedCol (j : Index) (p : Bit × Bit) (i : Index) :=
  col j p.1 i + p.2 * mask i j

theorem legal : ∀ (i : Index) (p : Bit × Bit),
    (∑ j, maskedRow i p j) = 0 ∧ (∑ j, maskedCol i p j) = 1 := by decide

theorem preserves : ∀ (i j : Index) (x y s : Bit),
    maskedRow i (x,s) j = maskedCol j (y,s) i ↔ row i x j = col j y i := by decide

theorem distinct : ∀ (i : Index) (p q : Bit × Bit),
    ((∀ j, maskedRow i p j = maskedRow i q j) → p = q) ∧
    ((∀ j, maskedCol i p j = maskedCol i q j) → p = q) := by decide

end
end DeepThought.SquareSolo
