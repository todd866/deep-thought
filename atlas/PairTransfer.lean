import CurvatureBand

namespace DeepThought.PairTransfer
open Real Set Finset
noncomputable section

def shift (x : ℝ) := 2*arctan (√3*sin x)
def primitive (x : ℝ) := arctan (sin x*cos x/(1+sin x^2))

theorem density (a x : ℝ) (h : |a| < 1) : 0 < 1+a*cos x := by
  have e := mul_le_of_le_one_right (abs_nonneg a) (abs_cos_le_one x)
  rw [← abs_mul] at e
  linarith [neg_le_abs (a*cos x)]

theorem phaseDerivative (x : ℝ) : HasDerivAt primitive (cos (shift x)) x := by
  have s := (hasDerivAt_id' x).sin
  have c := (hasDerivAt_id' x).cos
  have p : 0 < 1+sin x^2 := by positivity
  have e := sin_sq_add_cos_sq x
  unfold primitive shift
  convert ((s.mul c).div ((s.pow 2).const_add 1) p.ne').arctan using 1
  rw [cos_two_mul, cos_arctan, div_pow, Real.sq_sqrt (by positivity),
    mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  field_simp
  ring_nf
  nlinarith [congrArg (fun z : ℝ => z*sin x^2) e,
    congrArg (fun z : ℝ => z*sin x^4) e]

theorem meanCos : (∫ x in (0:ℝ)..2*π, cos (shift x)) = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := primitive) (f' := fun x => cos (shift x)) (a := 0) (b := 2*π)
    (fun x _ => phaseDerivative x)
    ((show Continuous (fun x => cos (shift x)) by unfold shift; fun_prop).intervalIntegrable _ _)
  simpa [primitive] using h

theorem halfTurn (x : ℝ) : shift (x+π) = -shift x := by
  simp [shift, sin_add]

theorem meanSin : (∫ x in (0:ℝ)..2*π, sin (shift x)) = 0 := by
  have p : Function.Periodic (fun x => sin (shift x)) (2*π) := by
    intro x
    simp [shift]
  have e := p.intervalIntegral_add_eq π 0
  have move : (∫ x in (0:ℝ)..2*π, sin (shift (x+π))) =
      ∫ x in (0:ℝ)..2*π, sin (shift x) := by
    rw [intervalIntegral.integral_comp_add_right (fun x => sin (shift x))]
    simpa only [zero_add,add_comm (2*π)] using e
  simp only [halfTurn, sin_neg, intervalIntegral.integral_neg] at move
  linarith

theorem omitPhase (u : ℝ) : (∫ x in (0:ℝ)..2*π, cos (u-shift x)) = 0 := by
  have c : Continuous (fun x => cos u * cos (shift x)) := by unfold shift; fun_prop
  have s : Continuous (fun x => sin u * sin (shift x)) := by unfold shift; fun_prop
  simp_rw [cos_sub]
  rw [intervalIntegral.integral_add (c.intervalIntegrable _ _) (s.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, meanCos, meanSin]
  ring

/-- Integrate a marginal discrepancy bound against an accumulated budget. -/
theorem transient (H B rate weight : ℝ → ℝ) (e : ℝ)
    (start : H 0 = 0) (zero : B 0 = 0)
    (h : ∀ t ≥ 0, HasDerivAt H (rate t) t)
    (b : ∀ t ≥ 0, HasDerivAt B (weight t) t)
    (bound : ∀ t ≥ 0, rate t ≤ e*weight t) (t : ℝ) (p : 0 ≤ t) :
    H t ≤ e*B t := by
  have d := fun s (hs : 0 ≤ s) => (h s hs).sub ((b s hs).const_mul e)
  have a : AntitoneOn (fun s => H s - e*B s) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => (d s (interior_subset hs)).deriv.le.trans (sub_nonpos.mpr (bound s (interior_subset hs))))
  simpa [start,zero] using a (mem_Ici.mpr le_rfl) (mem_Ici.mpr p) p

end
end DeepThought.PairTransfer
