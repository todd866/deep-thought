import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace DeepThought.SquareCoverControl

theorem offset {x y : ℝ} (b : ℝ) (h : x ≠ y) : x + b ≠ y + b :=
  fun eq => h (add_right_cancel eq)

theorem sameDisplay {I : Type} (base signal : I → ℝ) (display : I → ℝ → ℝ)
    (radius : ℝ) (hr : 0 < radius)
    (cell : ∀ i x, |x - base i| < radius → display i x = base i)
    (small : ∀ i, |signal i - base i| ≤ 27 * radius / 32) :
    (fun i => display i (signal i)) = fun i => display i (base i) := by
  funext i
  rw [cell i (signal i) (by linarith [small i]), cell i (base i) (by simpa using hr)]

theorem chance {X : Type} (guess : X → ℝ) {x y : X} (h : x = y) :
    ((1 - guess x) + guess y) / 2 = 1 / 2 := by
  rw [h]
  linarith

end DeepThought.SquareCoverControl
