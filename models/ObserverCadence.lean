import Mathlib.Algebra.BigOperators.Field
import ObserverSurvey
import ObserverSearch

noncomputable section
namespace DeepThought.ObserverCadence
open Real Finset ObserverHopf

-- Reversing the second oscillator keeps both endpoints when w = 0.
def flip (p : Pair) : Pair := ⟨p.a,p.b,-p.c,-p.d⟩

theorem symmetry (p v : Pair) :
    H (flip p) = (-(H p).1, -(H p).2.1, (H p).2.2) ∧
    power (flip v) = power v ∧
    ObserverHolonomy.vertical (flip p) (flip v) = ObserverHolonomy.vertical p v := by
  simp only [flip, H, power, ObserverHolonomy.vertical, Prod.mk.injEq]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> ring

-- Averaging over independent relative signs in the second-moment calculation.
theorem mixture {m : ℕ} (a : Fin m → ℝ) (h : ℝ) :
    exp h * ∏ j, cosh (a j) ≤ exp (h + (∑ j, a j ^ 2)/2) := by
  rw [exp_add, Finset.sum_div, Real.exp_sum]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun j _ => (cosh_pos _).le) (fun j _ => cosh_le_exp_half_sq _))
    (exp_pos _).le

-- Mean norm at least 3/L implies mean squared norm at least 9/L².
theorem energy {m : ℕ} (r : Fin m → ℝ) (hm : 0 < m)
    (avg : 3*(m:ℝ) ≤ ∑ j, r j) :
    9*(m:ℝ) ≤ ∑ j, r j ^ 2 := by
  have a := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1:ℝ)) r
  simp at a
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
  nlinarith [show (0:ℝ) < m by positivity]

-- Signal energy and batch variance in units of 1/L².
theorem miss (E v m : ℝ) (signal : 9 ≤ E) (many : 1 ≤ m)
    (noise : 64*v^2 ≤ m) (small : 8*v ≤ m) :
    3*(6*v^2 + 4*v*E) < m*(E-4)^2 := by
  have h : 1 + 2*E < (E-4)^2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left h (show 0 < m by linarith),
    mul_le_mul_of_nonneg_right small (show 0 ≤ E by linarith)]

theorem loopCost (m : ℕ) (hm : 0 < m) :
    (m:ℝ)^2 * ((1/(m:ℝ))*(2-1/(m:ℝ))) = 2*m-1 := by
  field_simp

end DeepThought.ObserverCadence
