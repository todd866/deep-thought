import TwinEscape
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace DeepThought.TwinLaunch
open Real TwinEscape
noncomputable section

def velocity (u x : ℝ) := √(u^2-4+(1+cos x)^2)
def clock (u x : ℝ) := ∫ y in (0:ℝ)..x, (velocity u y)⁻¹

theorem bounds {u : ℝ} (hu : 2 < u) (x : ℝ) :
    0 < velocity u x ∧ velocity u x ≤ u := by
  unfold velocity
  constructor
  · exact sqrt_pos.mpr (by nlinarith [sq_nonneg (1+cos x)])
  · rw [sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [cos_le_one x,neg_one_le_cos x]

theorem tick {u : ℝ} (hu : 2 < u) (x : ℝ) :
    HasDerivAt (clock u) (velocity u x)⁻¹ x := by
  have c : Continuous (fun y => (velocity u y)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun y => (bounds hu y).1.ne')
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

theorem onto {u : ℝ} (hu : 2 < u) : Function.Surjective (clock u) := by
  have p : 0 < u := by linarith
  have d (x : ℝ) : HasDerivAt (fun y => clock u y - y/u) ((velocity u x)⁻¹-1/u) x :=
    (tick hu x).sub ((hasDerivAt_id' x).div_const u)
  have m : Monotone (fun y => clock u y - y/u) := by
    apply monotone_of_deriv_nonneg (fun x => (d x).differentiableAt)
    intro x
    rw [(d x).deriv,sub_nonneg,← one_div]
    exact one_div_le_one_div_of_le (bounds hu x).1 (bounds hu x).2
  have z : clock u 0 = 0 := by simp [clock]
  have c : Continuous (clock u) :=
    continuous_iff_continuousAt.mpr fun x => (tick hu x).continuousAt
  intro y
  let b := |y| * u
  have hb : 0 ≤ b := by unfold b; positivity
  have e : b/u = |y| := mul_div_cancel_right₀ _ p.ne'
  have l := m (show -b ≤ 0 by linarith)
  have r := m hb
  dsimp only at l r
  rw [z,neg_div,e,zero_div] at l
  rw [z,e,zero_div] at r
  obtain ⟨x,_,h⟩ := intermediate_value_Icc (show -b ≤ b by linarith) c.continuousOn
    (show y ∈ Set.Icc (clock u (-b)) (clock u b) from
      ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩)
  exact ⟨x,h⟩

theorem launch (u : ℝ) (hu : 2 < u) : ∃ s : Run, s.v 0 = u := by
  have m : StrictMono (clock u) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(tick hu x).deriv]
    exact inv_pos.mpr (bounds hu x).1
  let f := m.orderIsoOfSurjective _ (onto hu)
  let a := fun t => f.symm t
  have h0 : a 0 = 0 := by
    apply f.injective
    rw [show f (a 0) = 0 from f.apply_symm_apply 0]
    change 0 = clock u 0
    simp [clock]
  have da (t : ℝ) : HasDerivAt a (velocity u (a t)) t := by
    have c : Continuous a := f.symm.continuous
    have h := HasDerivAt.of_local_left_inverse c.continuousAt (tick hu (a t))
      (inv_ne_zero (bounds hu (a t)).1.ne') (Filter.Eventually.of_forall fun y => f.apply_symm_apply y)
    rwa [inv_inv] at h
  have dv (t : ℝ) : HasDerivAt (fun x => velocity u (a x))
      (-sin (a t)*(1+cos (a t))) t := by
    have pos : 0 < u^2-4+(1+cos (a t))^2 := sqrt_pos.mp (bounds hu (a t)).1
    have h := (((((da t).cos).const_add 1).pow 2).const_add (u^2-4)).sqrt pos.ne'
    convert h using 1
    · rfl
    · simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
      unfold velocity
      have hp := Real.sqrt_pos.mpr pos
      field_simp
  have v0 : velocity u (a 0) = u := by
    rw [h0,velocity,cos_zero,show u^2-4+(1+1)^2 = u^2 by ring,sqrt_sq (by linarith)]
  exact ⟨⟨a,fun t => velocity u (a t),da,dv,h0,by simpa only [v0] using hu⟩,v0⟩

end
end DeepThought.TwinLaunch
