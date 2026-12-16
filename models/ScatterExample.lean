import ScatterForecast

/-! A checkable case for record_audit.py. Fix both exact initial readings
and the readings at tick one. The total budget leaves the next sign open.
A single additional input-cell calibration determines it. -/
namespace DeepThought.ScatterExample
open ScatterGate ScatterLine ScatterReach ScatterForecast ScatterWindow
noncomputable section

def prefixData : Line Bool
  | 0 => fun i => if i then -3 else 7
  | _+1 => fun i => if i then -3/5 else 23/5

theorem feasible : Feasible prefixData 1 (178/3) := by
  rw [feasible_iff]
  constructor
  · intro k hk
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> norm_num [avg, prefixData]
  · norm_num [price, ScatterGate.sq, ScatterHistory.input, err, avg, prefixData]

theorem interval (x : ℝ) :
    (∃ w, Next prefixData 1 (178/3) w ∧ w true = x) ↔ (x - 11/25)^2 ≤ 4/15 := by
  rw [coordinate_iff _ _ _ feasible]
  norm_num [centre, projected, radiusSq, price, prefixData, ScatterGate.sq,
    ScatterHistory.input, err, avg]

theorem alternatives :
    (∃ w, Next prefixData 1 (178/3) w ∧ w true = 11/25) ∧
    (∃ w, Next prefixData 1 (178/3) w ∧ w true = -1/25) ∧
    ¬ (∃ w, Next prefixData 1 (178/3) w ∧ w true = -1/5) := by
  rw [interval, interval, interval]
  norm_num

/-- A bound on just the cell arriving at tick one forces a positive
second reading at tick two. No measurement of the other cells is used. -/
theorem calibrated (s : State Bool) (first : (step s).1 = prefixData 1)
    (cap : ScatterGate.sq (s.2.1 1) ≤ 1/4) : 3/20 < (step^[2] s).1 true := by
  let u := s.2.1 1
  have small : (err u true)^2 ≤ 1/8 := by
    change ScatterGate.sq u ≤ _ at cap
    norm_num [err, avg, ScatterGate.sq] at cap ⊢
    nlinarith [sq_nonneg (u true + u false)]
  have lo : -(29/80 : ℝ) < err u true := by nlinarith
  have e : (step^[2] s).1 true = 11/25 + 4/5 * err u true := by
    change visible (step s).1 (s.2.1 1) true = _
    rw [first, visible]
    norm_num [prefixData, err, avg, u]
  linarith

end
end DeepThought.ScatterExample
