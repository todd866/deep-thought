import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Selection by a noisy ranking and testing by a second-batch list. -/
namespace DeepThought.SquareShotList

theorem displacement {r s u v T : ℝ} (hu : abs (u-r) < T)
    (hv : abs (v-s) < T) (hs : 3*T < s) (rank : v ≤ u) :
    T < r := by
  linarith [(abs_lt.mp hu).2, (abs_lt.mp hv).1]

theorem list_hit {first conditional hit : ℝ}
    (sep : 1/3 ≤ first + conditional)
    (small : first ≤ 1/12)
    (split : conditional ≤ hit + 1/12) :
    1/6 ≤ hit := by
  linarith

theorem list_cost {hit information surprise : ℝ} (size : 1/6 ≤ hit)
    (data : hit * surprise - Real.log 2 ≤ information)
    (positive : 0 ≤ surprise) :
    surprise/6 ≤ information + Real.log 2 := by
  linarith [mul_le_mul_of_nonneg_right size positive]

end DeepThought.SquareShotList
