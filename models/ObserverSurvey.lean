import ObserverTube

noncomputable section
namespace DeepThought.ObserverSurvey
open ObserverHopf ObserverHolonomy Finset

-- For a horizontal tangent, speed in the first complex coordinate
-- is total speed times the magnitude of the second coordinate.
theorem firstSpeed (p v : Pair) (unit : power p = 1)
    (tangent : p.a*v.a+p.b*v.b+p.c*v.c+p.d*v.d = 0)
    (hor : vertical p v = 0) :
    v.a^2+v.b^2 = (p.c^2+p.d^2)*power v := by
  unfold power at unit ⊢
  unfold vertical at hor
  linear_combination
    (p.a*v.a+p.b*v.b-p.c*v.c-p.d*v.d)*tangent +
    (p.a*v.b-p.b*v.a-p.c*v.d+p.d*v.c)*hor - (v.a^2+v.b^2)*unit

theorem height (p : Pair) (unit : power p = 1) :
    2*(1-(H p).2.2) = 4*(p.c^2+p.d^2) := by
  unfold power at unit
  simp only [H]
  linarith

-- A time with scaled displacement r is counted at all levels below r.
def hits (r : ℝ) (j : ℕ) := if (2:ℝ)^j ≤ r then (2:ℝ)^j else 0

theorem cover (n : ℕ) (r : ℝ) (cap : r ≤ 2^n) :
    r ≤ 1 + ∑ j ∈ range n, hits r j := by
  induction n with
  | zero => simpa using cap
  | succ n ih =>
    rw [sum_range_succ]
    by_cases e : (2:ℝ)^n ≤ r
    · have lower : ∀ m : ℕ, (2:ℝ)^m ≤ r →
          (2:ℝ)^m ≤ 1 + ∑ j ∈ range m, hits r j := by
        intro m
        induction m with
        | zero => simp
        | succ m prev =>
          intro h
          rw [pow_succ] at h ⊢
          have a : (2:ℝ)^m ≤ r := by linarith [show (0:ℝ) ≤ 2^m by positivity]
          rw [sum_range_succ, show hits r m = 2^m from ite_eq_left a]
          linarith [prev a]
      rw [show hits r n = 2^n from ite_eq_left e]
      rw [pow_succ] at cap
      linarith [lower n e]
    · rw [show hits r n = 0 from ite_eq_right e, add_zero]
      exact ih (le_of_not_ge e)

theorem weighted (n : ℕ) :
    (∑ j ∈ range n, ((j:ℝ)+1)/2^j) + ((n:ℝ)+2)*2/2^n = 4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    push_cast
    rw [← ih]
    ring

end DeepThought.ObserverSurvey
