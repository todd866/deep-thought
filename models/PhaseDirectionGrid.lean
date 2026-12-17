import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace DeepThought.PhaseDirectionGrid

/-- z is the mass of positive clean triples with odd error parity.
The reverse experiment contains a copy of the forward law of mass c. -/
theorem contrast {c q zF zR : ℝ} (overlap : zR ≥ c*zF)
    (cap : zF ≤ q) (hc : c ≤ 1) :
    1/4 - 2*(1-c)*q ≤ (3/4 + q - 2*zF) - (1/2 + q - 2*zR) := by
  linarith [mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr hc)]

theorem four {zF zR : ℝ} (overlap : zR ≥ 1/2*zF) (cap : zF ≤ 244/1000) :
    503/1000 ≤ ((3/4 + 244/1000 - 2*zF) + (1-(1/2 + 244/1000 - 2*zR)))/2 := by
  linarith [contrast overlap cap (by norm_num)]

theorem necessary {c zF zR : ℝ} (overlap : zR ≥ c*zF)
    (cap : zF ≤ 244/1000) (hc : c ≤ 1)
    (erase : 3/4 + 244/1000 - 2*zF = 1/2 + 244/1000 - 2*zR) :
    c ≤ 119/244 := by
  linarith [contrast overlap cap hc]

/-- Probabilities in units of 1/4000. The compatible and incompatible
parts of the reverse law have separate odd-error allocations. -/
def witness (bins extraPos target : Nat) : Bool :=
  let pos := 2000 - 6000/bins
  let neg := 2000 - 2000/bins
  let copied := 1952/bins
  let extraNeg := 976 - copied - extraPos
  decide (extraPos ≤ pos) && decide (extraNeg ≤ neg) &&
  copied + extraPos + extraNeg == 976 &&
  2000 + 976 - 2*(copied + extraPos) == target

theorem allocations : witness 4 0 2000 = true ∧ witness 8 232 2024 = true ∧
    3000 + 976 - 2*976 = 2024 := by decide +kernel

end DeepThought.PhaseDirectionGrid
