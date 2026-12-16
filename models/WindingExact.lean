import TwistRecord
import Mathlib.NumberTheory.Real.Irrational

/-! At a known irrational transverse coordinate one exact phase identifies the
winding. Two binary probes can test a single preselected winding if both ties
are counted as true. Both target readings then have zero margin. -/
namespace DeepThought.WindingExact
open Real TwistRecord
noncomputable section

/-- Rotation factor at time one. -/
def phase (y : ℝ) (n : ℤ) : Circle := Circle.exp (2 * π * n * y)

private theorem phase_inj {y : ℝ} (hy : Irrational y) : Function.Injective (phase y) := by
  intro n m e
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp e
  by_contra ne
  apply (hy.intCast_mul (sub_ne_zero.mpr ne)).ne_int k
  apply mul_left_cancel₀ Real.two_pi_pos.ne'
  push_cast
  linarith

/-- One full phase at any fixed starting phase distinguishes all windings. -/
theorem full_phase_iff {y : ℝ} (hy : Irrational y) (n m : ℤ) (z : Circle) :
    flow n y 1 z = flow m y 1 z ↔ n = m := by
  simp only [flow_formula, mul_one, mul_left_inj]
  exact (phase_inj hy).eq_iff

/-- Prepare the input so that the proposed winding n would return i.
The second input is the antipode of this one. -/
def probe (y : ℝ) (n : ℤ) : Circle := (phase y n)⁻¹ * Circle.exp (π/2)

private theorem quarter : (Circle.exp (π/2) : ℂ) = Complex.I := by
  simp only [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I]

private theorem readout (y : ℝ) (m : ℤ) (z : Circle) : flow m y 1 z = phase y m * z := by
  simp only [flow_formula, mul_one, phase]

/-- Both successes at the target occur exactly on the decision boundary. -/
theorem zero_margin (y : ℝ) (n : ℤ) :
    (flow n y 1 (probe y n) : ℂ).re = 0 ∧
    (flow n y 1 (-probe y n) : ℂ).re = 0 := by
  simp only [readout, probe, mul_neg, mul_inv_cancel_left, Circle.coe_neg, quarter,
    Complex.I_re, Complex.neg_re, neg_zero, and_self]

private theorem double_phase (y : ℝ) (n : ℤ) :
    phase y n * phase y n = phase y (n+n) := by
  unfold phase
  rw [← Circle.exp_add]
  push_cast
  congr 1
  ring

/-- This pair depends on the hypothesis n. It singles out the response
(true,true), with no requirement that other responses identify m. -/
theorem two_bits_iff {y : ℝ} (hy : Irrational y) (n m : ℤ) :
    (bit (flow m y 1 (probe y n)) = true ∧ bit (flow m y 1 (-probe y n)) = true) ↔
    m = n := by
  constructor
  · rintro ⟨hp, hm⟩
    let c := phase y m * (phase y n)⁻¹
    rw [readout, probe, ← mul_assoc] at hp
    rw [readout, probe, mul_neg, ← mul_assoc] at hm
    have pos : 0 ≤ ((c * Circle.exp (π/2) : Circle) : ℂ).re := of_decide_eq_true hp
    have neg : 0 ≤ ((-(c * Circle.exp (π/2)) : Circle) : ℂ).re := of_decide_eq_true hm
    simp only [Circle.coe_neg, Circle.coe_mul, quarter, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im] at pos neg
    have iz : (c : ℂ).im = 0 := by linarith
    have sq := Complex.sq_norm (c : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply, iz] at sq
    -- Two boundary hits permit either sign. Squaring removes that ambiguity.
    have hc : c * c = 1 := by
      apply Circle.ext
      apply Complex.ext
      · rw [Circle.coe_mul, Complex.mul_re, Circle.coe_one, Complex.one_re, iz]
        nlinarith
      · simp [Complex.mul_im, iz]
    unfold c at hc
    rw [mul_mul_mul_comm, ← mul_inv, double_phase, double_phase] at hc
    have h := phase_inj hy (mul_inv_eq_one.mp hc)
    omega
  · rintro rfl
    obtain ⟨a,b⟩ := zero_margin y m
    simp [bit, a, b]

end
end DeepThought.WindingExact
