import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Product affinity and the two-batch testing inequality. -/
namespace DeepThought.SquareShots

theorem affinity (xs : List ℝ) (ok : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    xs.prod ≤ 1 ∧ 1-xs.prod ≤ (xs.map (fun x => 1-x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := ok x (by simp)
    obtain ⟨a,b⟩ := ih (fun y h => ok y (by simp [h]))
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    constructor
    · nlinarith [hx.1,hx.2]
    · nlinarith [hx.2]

theorem root_error {a b : ℝ} (ha : 1/3 ≤ a) (hb : 1/3 ≤ b) :
    (a-b)^2 ≤ (9/4)*(a^2-b^2)^2 := by
  have h : 1 ≤ 9/4*(a+b)^2 := by nlinarith
  have t := mul_le_mul_of_nonneg_right h (sq_nonneg (a-b))
  calc
    _ = 1*(a-b)^2 := by ring
    _ ≤ (9/4*(a+b)^2)*(a-b)^2 := t
    _ = _ := by ring

theorem testing {u v w q a b : ℝ} (sep : 1/3 ≤ u+v+w)
    (left : u^2 ≤ q*a) (right : v^2 ≤ q*a) (middle : w^2 ≤ q*b) :
    1/27 ≤ q*(2*a+b) := by
  nlinarith [sq_nonneg (u-v), sq_nonneg (u-w), sq_nonneg (v-w),
    mul_nonneg (sub_nonneg.mpr sep) (show 0 ≤ u+v+w+1/3 by linarith)]

end DeepThought.SquareShots
