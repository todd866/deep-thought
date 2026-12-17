import CellDrift

namespace DeepThought.DriftInterval
open CellDrift
noncomputable section

/-- A supplied error bound suffices, without dividing by ν or K. -/
theorem positive (e ν t K P : ℝ) (ht : 0 < t)
    (err : |P - cell e ν t| ≤ K*t^2)
    (window : (2*ν*e^2 + 2*K)*t < e^2) : 0 < P := by
  rw [cell_mean] at err
  have h := (abs_le.mp err).1
  linarith [mul_lt_mul_of_pos_right window ht,
    mul_nonneg (sq_nonneg (e*ν*t)) ht.le]

theorem blind_pair (ν : ℝ) :
    (∀ t, BrokenPair.stretch (-1) ν t 0 0 0 + BrokenPair.stretch (-1) ν t Real.pi Real.pi Real.pi = 0) ∧
    HasDerivAt (cell (-1) ν) (1/2) 0 := by
  constructor
  · intro t
    rw [BrokenPair.paired]
    ring
  · convert initial_drift (-1) ν using 1
    norm_num

end
end DeepThought.DriftInterval
