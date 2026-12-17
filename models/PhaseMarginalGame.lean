import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace DeepThought.PhaseMarginalGame

-- A single random draw fixes the entire observed stream. Each entry of
-- f already averages all internal randomness of the sequential decision.
def alt (a b c : ℝ) : ℝ := (755*a + 244*b + c)/1000
def mix (a b c d : ℝ) : ℝ := (2375 * alt a b c + d)/2376

theorem rates :
    alt 0 1 0 = 244/1000 ∧ alt 0 0 1 = 1/1000 ∧
    mix 0 1 4 5 = 1/4 := by
  unfold mix alt
  exact ⟨by norm_num, by norm_num, by norm_num⟩

theorem upper (a b c d : ℝ) (hd : 0 ≤ d)
    (level : mix a b c d ≤ 1/20) :
    alt a b c ≤ 594/11875 := by
  unfold mix at level
  linarith

-- Probability of rejection on the first observed score.
def reject (x : ℝ) := (5-x)/95

theorem valid (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 5) :
    0 ≤ reject x ∧ reject x ≤ 1 := by
  unfold reject
  constructor <;> linarith

theorem expected (a b c d : ℝ) (mass : a+b+c+d = 1) :
    a * reject 0 + b * reject 1 + c * reject 4 + d * reject 5 =
      reject (b + 4*c + 5*d) := by
  unfold reject
  linarith

theorem level (x : ℝ) (h : 1/4 ≤ x) : reject x ≤ 1/20 := by
  unfold reject
  linarith

theorem lower (q t : ℝ) (hq : q ≤ 244/1000) (ht : t ≤ 1/1000) :
    594/11875 ≤ reject (q+4*t) := by
  unfold reject
  linarith

end DeepThought.PhaseMarginalGame
