import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! Lower bound by charging a rectangular array of extension costs.
The row and column index types may have different cardinalities. -/
namespace DeepThought.SquareMatching

theorem charge {I J : Type} [Fintype I] [Fintype J] (cost : I → J → ℝ)
    (lower upper : ℝ)
    (columns : ∀ j, lower ≤ ∑ i, cost i j)
    (rows : ∀ i, ∑ j, cost i j ≤ upper) :
    (Fintype.card J : ℝ) * lower ≤ (Fintype.card I : ℝ) * upper := by
  have a : ∑ _j : J, lower ≤ ∑ j, ∑ i, cost i j :=
    Finset.sum_le_sum (fun j _ => columns j)
  have b : ∑ i, ∑ j, cost i j ≤ ∑ _i : I, upper :=
    Finset.sum_le_sum (fun i _ => rows i)
  rw [Finset.sum_comm] at a
  simpa using a.trans b

theorem distinguish {base delta z : ℝ} (pos : 0 < delta)
    (h : abs (z-base) ≤ delta) : delta < abs (z-(base-3*delta)) := by
  linarith [(abs_le.mp h).1, le_abs_self (z-(base-3*delta))]

theorem deletion {p k info : ℝ} (hp : 0 < p) (hk : 0 < k)
    (rare : p*k ≤ 1)
    (bound : (2/3)*Real.log (1/p) - Real.log 2 ≤ info) :
    (2/3)*Real.log k - Real.log 2 ≤ info := by
  have upper : k ≤ 1 / p := (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact rare)
  have h := Real.log_le_log hk upper
  linarith

end DeepThought.SquareMatching
