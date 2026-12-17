import CoherenceCap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace DeepThought.HiddenHarmonic
open Real
noncomputable section

def total (f : ℝ → ℝ) := ∫ x in (0:ℝ)..2*π, f x

theorem cancel (f : ℝ → ℝ) (h c : ℝ) (hf : Continuous f)
    (per : Function.Periodic f (2*π)) (ne : c ≠ 1)
    (sym : ∀ x, f (x+h) + f (x-h) = (2*c)*f x) : total f = 0 := by
  have move (d : ℝ) : (∫ t in (0:ℝ)..2*π, f (t+d)) = total f := by
    unfold total
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add,add_comm (2*π)] using per.intervalIntegral_add_eq d 0
  have eq := congrArg (fun q : ℝ → ℝ => ∫ t in (0:ℝ)..2*π, q t) (funext sym)
  simp only [sub_eq_add_neg] at eq
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, move, intervalIntegral.integral_const_mul] at eq
  unfold total at *
  apply (mul_eq_zero.mp (show (c-1)*(∫ x in (0:ℝ)..2*π, f x) = 0 by linarith)).resolve_left
  exact sub_ne_zero.mpr ne

/-- All offsets, hence both quadratures of the measured harmonic. -/
theorem invisible (ρ : ℝ → ℝ) (h j b : ℝ)
    (c : Continuous ρ) (period : Function.Periodic ρ h)
    (whole : Function.Periodic (fun x => ρ x * cos (j*x+b)) (2*π))
    (ne : cos (j*h) ≠ 1) :
    total (fun x => ρ x * cos (j*x+b)) = 0 := by
  apply cancel _ h _ (by fun_prop) whole ne
  intro x
  have back : ρ (x-h) = ρ x := by simpa using (period (x-h)).symm
  rw [period x, back, show j*(x+h)+b = (j*x+b)+j*h by ring,
    show j*(x-h)+b = (j*x+b)-j*h by ring, cos_add, cos_sub]
  ring

theorem speedCap (g n x : ℝ) (p : 0 ≤ g) (q : 0 < n) :
    |-(g/n)*sin (n*x)| ≤ g/n := by
  rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg p q.le)]
  exact mul_le_of_le_one_right (div_nonneg p q.le) (abs_sin_le_one _)

theorem peak (x : ℝ) :
    let R := (exp x-1)/(exp x+1)
    (1+R)/(1-R) = exp x := by
  dsimp
  have p := exp_pos x
  have e : 1-(exp x-1)/(exp x+1) = 2/(exp x+1) := by field_simp; ring
  rw [e]
  field_simp
  ring

theorem paired (x y : ℝ) :
    (cos x-cos y)^2 + (sin x-sin y)^2 = 2*(1-cos (x-y)) := by
  rw [cos_sub]
  linear_combination sin_sq_add_cos_sq x + sin_sq_add_cos_sq y

theorem typical (u v x : ℝ) (p : 0 ≤ v) (h : 0 ≤ cos x) :
    u ≤ u+v*cos x := le_add_of_nonneg_right (mul_nonneg p h)

end
end DeepThought.HiddenHarmonic
