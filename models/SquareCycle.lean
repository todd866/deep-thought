import SquareRecover

/-! A six-cell alternative when the selected pair remains coherent.
The angle correlation for a Bell pair is supplied separately. -/
namespace DeepThought.SquareCycle
open SquareLocal
noncomputable section

def row (i : Index) (a : Bit) : Index → Bit :=
  if i = 0 then fun j => if j = 1 then 0 else a
  else if i = 1 then fun j => if j = 2 then 0 else a+1
  else fun j => if j = 0 then 0 else a

def col (j : Index) (b : Bit) : Index → Bit :=
  if j = 0 then fun i => if i = 2 then 0 else if i = 0 then b else b+1
  else if j = 1 then fun i => if i = 0 then 0 else if i = 1 then b+1 else b
  else fun i => if i = 1 then 0 else if i = 2 then b else b+1

theorem legal : ∀ (i : Index) (x : Bit),
    (∑ j, row i x j) = 0 ∧ (∑ j, col i x j) = 1 := by decide

theorem agreement : ∀ (i j : Index) (a b : Bit),
    row i a j = col j b i ↔ j = i + 1 ∨ a+b = (if i = 0 ∧ j = 2 then 1 else 0) := by
  decide

def score (c : ℝ) := (3 + 6 * ((1+c)/2)) / 9

theorem gain : (7 + Real.sqrt 2)/9 < score (Real.sqrt 3 / 2) := by
  have lo : (17:ℝ)/10 < Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hi : Real.sqrt 2 < (3:ℝ)/2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  unfold score
  linarith

end
end DeepThought.SquareCycle
