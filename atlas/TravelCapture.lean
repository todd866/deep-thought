import PrimeCapture
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

namespace DeepThought.TravelCapture
open Real Set MeasureTheory PrimeCapture Filter
open scoped Topology
noncomputable section

abbrev FieldState := ℝ → ℝ
def shift (d : ℝ) (f : FieldState) : FieldState := fun x => f (x+d)
def pulse (r : ℝ) : FieldState := fun x => r * exp (-|x|)
def energy (f : FieldState) := ∫ x : ℝ, (f x)^2
def sensor (f : FieldState) := (∫ x in (0:ℝ)..1, f x)/(1-exp (-1))

theorem compose (s t : ℝ) (f : FieldState) : shift s (shift t f) = shift (s+t) f := by
  funext x
  simp [shift,add_assoc]

theorem reversible (t : ℝ) (f : FieldState) : shift (-t) (shift t f) = f := by
  rw [compose,neg_add_cancel]
  funext x
  simp [shift]

theorem conserved (t : ℝ) (f : FieldState) : energy (shift t f) = energy f :=
  integral_add_right_eq_self (fun x => (f x)^2) t

theorem pulse_energy (r : ℝ) : energy (pulse r) = r^2 := by
  have e (x : ℝ) : (pulse r x)^2 = r^2 * exp (-2 * |x|) := by
    rw [pulse,mul_pow,pow_two (exp _),← exp_add]
    ring_nf
  unfold energy
  simp_rw [e]
  rw [integral_const_mul,integral_comp_abs (f := fun x => exp (-2*x)),
    integral_exp_mul_Ioi (by norm_num)]
  norm_num

theorem separation (r s t : ℝ) :
    energy (shift t (pulse r) - shift t (pulse s)) = (r-s)^2 := by
  rw [show shift t (pulse r) - shift t (pulse s) = shift t (pulse (r-s)) by
        funext x; simp [shift,pulse,sub_mul],conserved,pulse_energy]

theorem bounded (r d x : ℝ) : |shift d (pulse r) x| ≤ |r| := by
  simp only [shift,pulse,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (by simp))

theorem measured (r v t : ℝ) (hv : 0 < v) (ht : 0 ≤ t) :
    sensor (shift (v*t) (pulse r)) = weight r v t := by
  have p : 0 < 1-exp (-1) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  unfold sensor
  apply (div_eq_iff p.ne').mpr
  calc
    _ = ∫ x in (0:ℝ)..1, weight r v t * exp (x * (-1)) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      have h : 0 ≤ x + v*t := add_nonneg hx.1 (mul_nonneg hv.le ht)
      simp only [shift,pulse,abs_of_nonneg h,weight,mul_assoc,← exp_add]
      ring_nf
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_right exp
        (by norm_num : (-1:ℝ) ≠ 0),integral_exp]
      norm_num

def observed (a b r v t : ℝ) :=
  2*arctan (blend a b (sensor (shift (v*t) (pulse r))))

theorem trajectory (a b r v t : ℝ) (hv : 0 < v) (ht : 0 ≤ t) :
    observed a b r v t = angle a b r v t := by
  rw [observed,measured r v t hv ht,angle]

theorem phase_law (a b r S : ℝ) (ab : a*b = 1) (lt : a < b)
    (hr : 0 < r) (hs : 0 < S) (t : ℝ) (ht : 0 < t) :
    let v := (b-a)/(2*S)
    HasDerivAt (observed a b r v)
      (1/S - ((a+b)/2)/S * sin (observed a b r v t)) t := by
  intro v
  have hv : 0 < v := div_pos (sub_pos.mpr lt) (by positivity)
  rw [trajectory a b r v t hv ht.le]
  apply (ode a b r S hr hs ab t).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with u hu
  exact trajectory a b r v u hv hu.le

theorem settles (a b r v : ℝ) (hv : 0 < v) :
    Tendsto (observed a b r v) atTop (𝓝 (2*arctan a)) := by
  apply (PrimeCapture.limit a b r v hv).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (trajectory a b r v t hv ht).symm

theorem local_decay (r v x : ℝ) (hv : 0 < v) :
    Tendsto (fun t => shift (v*t) (pulse r) x) atTop (𝓝 0) := by
  have g : Tendsto (fun t : ℝ => x+v*t) atTop atTop :=
    tendsto_atTop_add_const_left _ x (tendsto_id.const_mul_atTop hv)
  have h := (tendsto_exp_neg_atTop_nhds_zero.comp g).const_mul r
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [g.eventually (eventually_ge_atTop (0:ℝ))] with t ht
  change 0 ≤ x + v*t at ht
  simp only [Function.comp_apply,shift,pulse,abs_of_nonneg ht]

theorem moving_readout (r d : ℝ) : shift d (pulse r) (-d) = r := by
  simp [shift,pulse]

end
end DeepThought.TravelCapture
