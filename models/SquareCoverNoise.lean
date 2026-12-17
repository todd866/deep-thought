import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Certified sign tracking and the equality case of sampling ambiguity. -/
namespace DeepThought.SquareCoverNoise
open Real

theorem track {X : Type} [MetricSpace X] {a b u v w : X} {e B : ℝ}
    (start : dist a u ≤ e) (step : dist u v ≤ B) (finish : dist v b ≤ e)
    (opposite : dist a w = π - dist a b) (safe : B + 2*e < π/2) :
    dist a b < dist a w := by
  linarith [dist_triangle a u v, dist_triangle a v b]

theorem forced {X : Type} [MetricSpace X] {a b u v w : X} {e B : ℝ}
    (start : dist a u ≤ e) (step : dist u v ≤ B) (finish : dist v b ≤ e)
    (opposite : dist a w = π - dist a b) (safe : dist a w + B + 2*e < π) :
    dist a b < dist a w := by
  linarith [dist_triangle a u v, dist_triangle a v b]

theorem ambiguous {e B : ℝ} (hi : e < π/4)
    (hbound : π/2 ≤ B+2*e) :
    abs ((π/2-e)-e) ≤ B ∧ abs ((-π/2+e)-(-e)) ≤ B ∧
      (-π/2+e)+π = π/2+e := by
  refine ⟨abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, ?_⟩ <;> linarith

theorem column {r E m h : ℝ} (rp : 0 < r) (small : 5*E ≤ r)
    (selected : r-E ≤ m) (perp : m*h ≤ E) : h ≤ 1/4 := by
  apply le_of_mul_le_mul_left _ (show 0 < m by linarith)
  linarith

end DeepThought.SquareCoverNoise
