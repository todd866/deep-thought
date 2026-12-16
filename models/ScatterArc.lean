import ScatterGate
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! A continuous family of two-coordinate inputs with fixed squared
amplitude. A single centred component distinguishes all dial settings. -/
namespace DeepThought.ScatterArc
open ScatterGate
noncomputable section

abbrev Dial := Set.Icc (0 : ℝ) 1

def arc (t : Dial) : Vec Bool :=
  fun i => if i then Real.sqrt (4 - t.val^2) / 2 else t.val / 2

theorem continuous_arc : Continuous arc := by
  apply continuous_pi
  intro i
  cases i <;> simp only [arc, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private theorem domain (t : Dial) : 0 ≤ 4 - t.val^2 := by
  nlinarith [t.property.1, t.property.2]

theorem unit (t : Dial) : ScatterGate.sq (arc t) = 1 := by
  norm_num [ScatterGate.sq, arc, Fintype.sum_bool, div_pow, Real.sq_sqrt (domain t)]
  ring

theorem coordinate (t : Dial) :
    err (arc t) true = (Real.sqrt (4 - t.val^2) - t.val) / 4 := by
  norm_num [err, avg, arc, Fintype.sum_bool]
  ring

theorem positive (t : Dial) : 0 < err (arc t) true := by
  have h : 1 < Real.sqrt (4 - t.val^2) := by
    refine lt_of_not_ge fun h => ?_
    nlinarith [Real.sqrt_nonneg (4 - t.val^2), Real.sq_sqrt (domain t),
      t.property.1, t.property.2]
  rw [coordinate]
  linarith [t.property.2]

theorem half (t : Dial) : err (arc t) true ≤ 1/2 := by
  rw [coordinate]
  nlinarith [t.property.1, Real.sq_sqrt (domain t), sq_nonneg t.val]

theorem decreasing : StrictAnti (fun t => err (arc t) true) := by
  intro a b h
  change a.val < b.val at h
  have e : Real.sqrt (4 - b.val^2) ≤ Real.sqrt (4 - a.val^2) :=
    Real.sqrt_le_sqrt (by nlinarith [a.property.1])
  simp only [coordinate]
  linarith

theorem injective : Function.Injective (fun t => err (arc t) true) := decreasing.injective

end
end DeepThought.ScatterArc
