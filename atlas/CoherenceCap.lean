import BoundedBeat
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace DeepThought.CoherenceCap
open Real
noncomputable section

/-- Fold about the mean direction. The folded density integrates to π. -/
theorem arcBound (f : ℝ → ℝ) (a Q : ℝ) (c : Continuous f)
    (p : 0 ≤ a) (h : a ≤ π) (width : Q*a = π)
    (lo : ∀ x : ℝ, 0 ≤ f x) (hi : ∀ x : ℝ, f x ≤ Q)
    (mass : (∫ x in (0:ℝ)..π, f x) = π) :
    (∫ x in (0:ℝ)..π, f x * cos x) ≤ Q * sin a := by
  let g := fun x => f x * cos x - cos a * f x
  let k := fun x => Q * cos x - Q * cos a
  have cg : Continuous g := by unfold g; fun_prop
  have ck : Continuous k := by unfold k; fun_prop
  have inner : (∫ x in (0:ℝ)..a, g x) ≤ ∫ x in (0:ℝ)..a, k x := by
    apply intervalIntegral.integral_mono_on p (cg.intervalIntegrable _ _) (ck.intervalIntegrable _ _)
    intro x hx
    unfold g k
    linarith [mul_le_mul_of_nonneg_right (hi x)
      (sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi hx.1 h hx.2))]
  have outer : (∫ x in a..π, g x) ≤ 0 := by
    have aux := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (f := fun x => -g x) h
      (fun x hx => by
        unfold g
        linarith [mul_le_mul_of_nonneg_left
          (cos_le_cos_of_nonneg_of_le_pi p hx.2 hx.1) (lo x)])
    rw [intervalIntegral.integral_neg] at aux
    linarith
  have whole : (∫ x in (0:ℝ)..π, g x) ≤ ∫ x in (0:ℝ)..a, k x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable 0 a)
      (cg.intervalIntegrable a π)]
    linarith
  unfold g k at whole
  have c1 : Continuous (fun x => f x * cos x) := by fun_prop
  have c2 : Continuous (fun x => cos a * f x) := by fun_prop
  have c3 : Continuous (fun x => Q * cos x) := by fun_prop
  have c4 : Continuous (fun _ : ℝ => Q * cos a) := continuous_const
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable 0 π) (c2.intervalIntegrable 0 π),
      intervalIntegral.integral_const_mul, mass,
      intervalIntegral.integral_sub (c3.intervalIntegrable 0 a) (c4.intervalIntegrable 0 a),
      intervalIntegral.integral_const_mul, integral_cos, sin_zero,
      intervalIntegral.integral_const, smul_eq_mul] at whole
  linarith [congrArg (fun x : ℝ => x*cos a) width]

theorem diameter (r M J : ℝ) (pr : 0 < r) (h : 2*r*J ≤ 2*M) :
    J ≤ M/r := by
  rw [le_div_iff₀ pr]
  linarith

end
end DeepThought.CoherenceCap
