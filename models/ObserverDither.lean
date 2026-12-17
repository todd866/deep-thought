import ObserverCube
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace DeepThought.ObserverDither
open ObserverCube

-- Silence probability for a positive input under uniform noise in [-r,r].
def quiet (x r : ℝ) := if r ≤ x then 0 else (r-x)/(2*r)
def accuracy (r : ℝ) := (quiet 1 r + (1-quiet 3 r))/2

theorem optimal (r : ℝ) : accuracy r ≤ 2/3 ∧ (accuracy r = 2/3 ↔ r = 3) := by
  rcases le_or_gt r 1 with h | h
  · norm_num [accuracy, quiet, h, show r ≤ 3 by linarith]
    linarith
  have pos : 0 < r := by linarith
  rcases lt_trichotomy r 3 with l | l | l
  · have a : accuracy r < 2/3 := by
      simp only [accuracy, quiet, ite_eq_right (not_le.mpr h), ite_eq_left l.le]
      field_simp
      linarith
    exact ⟨a.le, iff_of_false a.ne l.ne⟩
  · subst r; norm_num [accuracy, quiet]
  · have a : accuracy r < 2/3 := by
      simp only [accuracy, quiet, ite_eq_right (not_le.mpr h), ite_eq_right (not_le.mpr l)]
      field_simp
      linarith
    exact ⟨a.le, iff_of_false a.ne l.ne'⟩

theorem peak (b : Code) : trace b 0 = 2 + digit (b 0) := by
  simp [trace, signal, ObserverNoiseless.sample, headDigit]

def rate (b : Code) (n : ℕ) := (4 + trace b n)/8

theorem inside (b : Code) (n : ℕ) : |trace b n| ≤ 10/3 := by
  unfold trace signal
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
  have h := abs_le.mp (bounded b (ObserverNoiseless.sample n)).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem rateEmbedding : Topology.IsClosedEmbedding rate := by
  have hc : Continuous rate := by
    apply continuous_pi
    intro n
    exact (continuous_const.add (continuousAtTime (ObserverNoiseless.sample n))).div_const 8
  apply hc.isClosedEmbedding
  intro b c eq
  apply recover
  funext n
  have h := congrFun eq n
  unfold rate at h
  linarith

theorem ten : (99:ℝ)/100 < 1 - (2/3:ℝ)^10/2 := by norm_num

end DeepThought.ObserverDither
