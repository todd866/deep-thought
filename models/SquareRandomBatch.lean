import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Paired executions under the same observer coins. -/
namespace DeepThought.SquareRandomBatch

theorem disjoint {a b z e : ℝ} (gap : 2*e < |a-b|)
    (ha : |z-a| ≤ e) (hb : |z-b| ≤ e) : False := by
  rw [abs_sub_comm] at ha
  linarith [abs_sub_le a z b]

theorem paired {a b x y e : ℝ} (gap : 2*e < |a-b|)
    (leak hit : Prop) [Decidable leak] [Decidable hit]
    (same : ¬leak → ¬hit → x = y) :
    (if |x-a| ≤ e then (1 : ℝ) else 0) + (if |y-b| ≤ e then 1 else 0) ≤
      1 + (if leak then 1 else 0) + (if hit then 1 else 0) := by
  by_cases u : leak
  · simp only [ite_eq_left u]; split_ifs <;> norm_num
  by_cases v : hit
  · simp only [ite_eq_left v]; split_ifs <;> norm_num
  rw [same u v, ite_eq_right u, ite_eq_right v]
  split_ifs with ha hb
  · exact (disjoint gap ha hb).elim
  all_goals norm_num

theorem cost {Ω : Type} [Fintype Ω] (w a b l h : Ω → ℝ)
    (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (bound : ∀ i, a i + b i ≤ 1 + l i + h i)
    (success : 4/3 ≤ ∑ i, w i * (a i + b i))
    {α β q₁ q₂ : ℝ} (first : ∑ i, w i * l i ≤ α*q₁)
    (second : ∑ i, w i * h i ≤ β*q₂) :
    1/3 ≤ α*q₁ + β*q₂ := by
  have t : ∑ i, w i * (a i + b i) ≤ ∑ i, w i * (1 + l i + h i) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (bound i) (nonneg i))
  simp only [mul_add, mul_one, Finset.sum_add_distrib, total] at t success
  linarith

end DeepThought.SquareRandomBatch
