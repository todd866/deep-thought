import SquareLine

/-! Telescoping the exceptional groups requires only separate affinity,
a global ceiling of nine, and the cycle bound at the dominant corner. -/
namespace DeepThought.SquareRound
open scoped RealInnerProductSpace
open SquareBudget
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def blend (r : ℝ) (x y : E) := (1-r) • x + r • y

theorem grouped (p q : ℝ) (x y : E) (a : ‖x‖ ≤ p) (b : ‖y‖ ≤ q) :
    ∃ u : E, ‖u‖ ≤ 1 ∧ (p+q) • u = x-y := by
  have h : ‖x-y‖ ≤ p+q := (norm_sub_le x y).trans (add_le_add a b)
  rcases (norm_nonneg _).trans h |>.eq_or_lt with e | pos
  · have eq := norm_eq_zero.mp (le_antisymm (h.trans e.ge) (norm_nonneg _))
    exact ⟨0,by simp,by rw [eq,smul_zero]⟩
  refine ⟨(p+q)⁻¹ • (x-y),?_,smul_inv_smul₀ pos.ne' _⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_le_iff₀ pos,mul_one]
  exact h

theorem cell (r : ℝ) (x y z : E) :
    ⟪blend r x y,z⟫ = (1-r)*⟪x,z⟫ + r*⟪y,z⟫ := by
  rw [blend,inner_add_left,real_inner_smul_left,real_inner_smul_left]

variable {I : Type*} [Fintype I] [DecidableEq I]

def UnitBox (w : I → ℝ) := ∀ i, 0 ≤ w i ∧ w i ≤ 1

theorem telescope (score : (I → ℝ) → ℝ)
    (corner : score 0 ≤ 3+3*Real.sqrt 3)
    (bound : ∀ w, UnitBox w → score w ≤ 9)
    (linear : ∀ w i t, score (Function.update w i t) =
      (1-t) * score (Function.update w i 0) + t * score (Function.update w i 1))
    (r : I → ℝ) (box : UnitBox r) :
    score r ≤ 3+3*Real.sqrt 3 + 81/200 * (2 * ∑ i, r i) := by
  let part (s : Finset I) : I → ℝ := fun i => if i ∈ s then r i else 0
  have est (s : Finset I) :
      score (part s) ≤ 3+3*Real.sqrt 3 + 81/100 * ∑ i ∈ s, r i := by
    induction s using Finset.induction_on with
    | empty =>
      have e : part ∅ = 0 := by funext i; simp [part]
      simpa [e] using corner
    | @insert i s hi ih =>
      have a : part (insert i s) = Function.update (part s) i (r i) := by
        funext j
        by_cases e : j = i <;> simp [part,e]
      have b : Function.update (part s) i 0 = part s := by
        funext j
        by_cases e : j = i <;> simp [part,e,hi]
      have c : UnitBox (Function.update (part s) i 1) := by
        intro j
        by_cases e : j = i
        · simp [e]
        · rw [Function.update_of_ne e]
          by_cases k : j ∈ s <;> simp [part,k,box j]
      have lo : 819/100 < 3+3*Real.sqrt 3 := by
        nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
      have nn : 0 ≤ ∑ j ∈ s, r j := Finset.sum_nonneg fun j _ => (box j).1
      rw [a,linear,b,Finset.sum_insert hi]
      have w := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (box i).2)
      have v := mul_le_mul_of_nonneg_left (bound _ c) (box i).1
      nlinarith [(box i).1,mul_nonneg (box i).1 nn]
  have e : part Finset.univ = r := by funext i; simp [part]
  have k := est Finset.univ
  rw [e] at k
  linarith

end
end DeepThought.SquareRound
