import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A phase with two stable positions per turn. The drift can vary
with time, separately at every coordinate. A common law holds both
signs without access to the command after preparation. -/
namespace DeepThought.LockBarrier
open Real Set
noncomputable section

/-- The additive drive is the residual in the differential equation. -/
def Flow (g ε : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ v, HasDerivAt x v t ∧ |v + g * sin (2*x t)| ≤ ε

variable {g ε : ℝ} {x : ℝ → ℝ}

theorem upper (hg : 0 ≤ g) (budget : ε ≤ g) (law : Flow g ε x)
    (init : x 0 ≤ π/4) {T : ℝ} (hT : 0 ≤ T) : x T ≤ π/4 := by
  by_contra! fail
  let k := 2*g+1
  let a := (x T - π/4)/(2*exp (k*T))
  have ha : 0 < a := div_pos (sub_pos.mpr fail) (by positivity)
  let B := fun t => π/4 + a * exp (k*t)
  let D := fun t => a * (exp (k*t) * k)
  have derivB (t : ℝ) : HasDerivAt B (D t) t := by
    simpa only [B,D,mul_one] using
      ((((hasDerivAt_id' t).const_mul k).exp).const_mul a).const_add (π/4)
  have cont : ContinuousOn x (Icc 0 T) := by
    intro t ht
    obtain ⟨v,hv,_⟩ := law t ht.1
    exact hv.continuousAt.continuousWithinAt
  have dx (t : ℝ) (ht : t ∈ Ico 0 T) : HasDerivWithinAt x (deriv x t) (Ici t) t := by
    obtain ⟨v,hv,_⟩ := law t ht.1
    rw [hv.deriv]
    exact hv.hasDerivWithinAt
  have start : x 0 ≤ B 0 := init.trans (le_add_of_nonneg_right (by positivity))
  have bound (t : ℝ) (ht : t ∈ Ico 0 T) (e : x t = B t) : deriv x t < D t := by
    obtain ⟨v,hv,force⟩ := law t ht.1
    rw [hv.deriv]
    have trig := (abs_le.mp (abs_sin_sub_sin_le (π/2) (2*x t))).2
    rw [sin_pi_div_two] at trig
    have diff : π/2 - 2*x t = -(2*(a*exp (k*t))) := by rw [e]; unfold B; ring
    rw [diff,abs_neg,abs_of_pos (by positivity)] at trig
    have step := mul_le_mul_of_nonneg_left trig hg
    have hpos := mul_pos ha (exp_pos (k*t))
    unfold D
    have eq : a * (exp (k*t) * k) = g*(2*(a*exp (k*t))) + a*exp (k*t) := by
      unfold k; ring
    rw [eq]
    linarith [(abs_le.mp force).2]
  have h := image_le_of_deriv_right_lt_deriv_boundary cont dx start derivB bound
    (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)
  have endval : B T = π/4 + (x T-π/4)/2 := by
    unfold B a
    field_simp
  linarith

theorem flip (law : Flow g ε x) : Flow g ε (fun t => -x t) := by
  intro t ht
  obtain ⟨v,hv,h⟩ := law t ht
  refine ⟨-v,hv.neg,?_⟩
  simpa only [mul_neg,sin_neg,← neg_add,abs_neg] using h

theorem stays (hg : 0 ≤ g) (budget : ε ≤ g) (law : Flow g ε x)
    (init : |x 0| ≤ π/4) {T : ℝ} (hT : 0 ≤ T) : |x T| ≤ π/4 := by
  exact abs_le.mpr ⟨neg_le.mp (upper hg budget (flip law)
    (neg_le.mpr (abs_le.mp init).1) hT),upper hg budget law (abs_le.mp init).2 hT⟩

/-- Above threshold a bounded drive can carry the phase all the way
to the opposite well. The linear path specifies that drive explicitly. -/
theorem stride (hg : 0 ≤ g) (h : g < ε) :
    Flow g ε (fun t => (ε-g)*t) := by
  intro t _
  refine ⟨ε-g,by simpa only [mul_one] using (hasDerivAt_id' t).const_mul (ε-g),?_⟩
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hg,abs_of_pos (sub_pos.mpr h)]
  linarith [mul_le_mul_of_nonneg_left (abs_sin_le_one (2*((ε-g)*t))) hg]

end
end DeepThought.LockBarrier
