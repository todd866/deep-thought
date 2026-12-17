import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepThought.PhaseWindowOpt

/-- The overlap of three unit-width strips as a function of normalized
absolute displacement on the non-wrapping domain. -/
noncomputable def overlap (d : ℝ) : ℝ :=
  if d ≤ 1/2 then 3/4 - d^2 else (3/2-d)^2 / 2

theorem forced {d : ℝ} (hd : 0 ≤ d) (cap : d ≤ 3/2)
    (cal : overlap d = 1/10) :
    1/2 < d ∧ 5*(3/2-d)^2 = 1 ∧ d ≤ 1053/1000 := by
  unfold overlap at cal
  split at cal
  · next h => nlinarith
  · next h =>
      refine ⟨by linarith, by linarith, ?_⟩
      by_contra! bad
      nlinarith [mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr bad.le)]

theorem split_cost (x u z : ℝ) :
    (x-u+z)^2 ≤ 3*(x^2+u^2+z^2) := by
  nlinarith [sq_nonneg (x+u),sq_nonneg (x-z),sq_nonneg (u+z)]

theorem attainable (d : ℝ) (h : 1/2 < d) (cap : d ≤ 1053/1000)
    (cal : 5*(3/2-d)^2 = 1) :
    overlap d = 1/10 ∧
    5105/10000 + 12*(d/60)^2 < 5142/10000 := by
  simp only [overlap, not_le.mpr h, ↓reduceIte]
  constructor
  · linarith
  · nlinarith

end DeepThought.PhaseWindowOpt
