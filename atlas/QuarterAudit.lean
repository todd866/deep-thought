import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepThought.QuarterAudit
noncomputable section

def radial (s : ℝ) := (-512/105 : ℝ) * (s^6 * (13*s^2-7)^2 * (1-s^2)^7 * (7-31*s^2))

set_option maxHeartbeats 1400000 in
theorem production :
    (∫ s in (0:ℝ)..1, radial s) = -1778384896/75293843625 := by
  have expansion : radial = fun s => (-512/105 : ℝ) * (
      (343:ℝ)*s^6 +
      (-5194:ℝ)*s^8 +
      (33579:ℝ)*s^10 +
      (-123672:ℝ)*s^12 +
      (289758:ℝ)*s^14 +
      (-453852:ℝ)*s^16 +
      (483294:ℝ)*s^18 +
      (-346584:ℝ)*s^20 +
      (160587:ℝ)*s^22 +
      (-43498:ℝ)*s^24 +
      (5239:ℝ)*s^26) := by
    funext s
    unfold radial
    ring
  rw [expansion, intervalIntegral.integral_const_mul]
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only [intervalIntegral.integral_add]
  norm_num [intervalIntegral.integral_const_mul, integral_pow]

theorem cancel (p : ℝ) :
    p + (-p) + p + (-p) + p + (-p) + p + (-p) = 0 := by ring

theorem energy_order (v Z P : ℝ) (hv : 0 < v) (hp : 0 < P) :
    2*v^2*Z - 2*v*(8*P) < 2*v^2*Z ∧
    2*v^2*Z < 2*v^2*Z - 2*v*(-8*P) := by
  constructor <;> linarith [mul_pos hv hp]

theorem vertical_share (H V : ℝ) (h : 4*H = 3*V) :
    7*V = 4*(H+V) ∧ 2*(H+V-3*V) = -(20/7)*((H+V)/2) := by
  constructor <;> linarith

-- Positive-production orientation is the negative of the Cartesian template.
theorem curvature_coefficient :
    -(3 * (-436207616 / 500528875 : ℝ) + (-6610223104 / 6506875375)) =
      2147483648 / 591534125 := by norm_num

theorem balanced_power (v c big small common : ℝ) (balance : big + small = 0) :
    common - 2*v^2*c*(big + 4*small) = common - 6*v^2*c*small := by
  rw [show big = -small by linarith]
  ring

theorem curvature_order (v c a b common : ℝ) (hv : 0 < v) (hc : 0 < c) (h : a < b) :
    common - 6*v^2*c*b < common - 6*v^2*c*a := by
  have hpos : 0 < 6*v^2*c := by positivity
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left h hpos) common

-- Averaging removes any linear response on a zero-sum rotation orbit.
theorem orbit_tie {V : Type*} [AddCommGroup V] (L : V →+ ℝ)
    (a b c d : V) (hs : a + b + c + d = 0)
    (hb : L b = L a) (hc : L c = L a) (hd : L d = L a) : L a = 0 := by
  have h := congrArg L hs
  simp only [map_add, map_zero] at h
  linarith

-- A quadratic response has the same mean over opposite relative phases.
theorem opposite_phase (base x y : ℝ) :
    (base + x) + (base - x) = (base + y) + (base - y) := by ring

theorem mixed_mean (base a b cross : ℝ) :
    ((base + a + b + cross) + (base + a + b - cross))/2 + base =
      (base + a) + (base + b) := by ring

-- Unit-ball moments divided by π, supplied by the exact polynomial solver.
theorem far_sign :
    0 < (159987531776 / 106992551791125 : ℝ) * (2046820352 / 10756263375) := by
  norm_num

-- Each edge and each diagonal counted once, after averaging relative phase.
theorem grouped_saves (base weight side diagonal : ℝ)
    (hw : 0 < weight) (hd : diagonal < side) :
    base - weight * (-2 * diagonal) <
      base - weight * (-4 * side + 2 * diagonal) := by
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (by linarith) hw) base

theorem phase_zero (x a b c d : ℝ) (h : a+b+c+d = 0) :
    x*a + x*b + x*c + x*d = 0 := by
  rw [← mul_add, ← mul_add, ← mul_add, h, mul_zero]

-- x = h², d = squared horizontal distance. Signs of the numerator and
-- its first two d-derivative numerators after clearing positive factors.
theorem angular_tail (x d : ℝ) (hx : 256 ≤ x) (hd : 0 ≤ d) (ht : d ≤ 26) :
    0 < 24*x^2 - 72*x*d + 9*d^2 ∧
    -360*x^2 + 540*x*d - 45*d^2 < 0 ∧
    0 < 5040*x^2 - 5040*x*d + 315*d^2 := by
  have h : 0 < x * (x - 3*d) := mul_pos (by linarith) (by linarith)
  have k : 0 ≤ x*d := mul_nonneg (by linarith) hd
  constructor
  · linarith [sq_nonneg d]
  constructor <;> linarith [sq_nonneg d]

theorem outer_gap (a b c d : ℝ) (hab : b < a) (hbc : c < b) (hcd : d < c) :
    b-c < a-d ∧ -(b-c) < a-d ∧ -(a-d) < a-d := by
  constructor
  · linarith
  constructor <;> linarith

theorem correction_signs :
    let a : ℝ := 767431 / 7316496
    let b : ℝ := -36614846 / 166860925
    a + b < 0 ∧ 0 < (17*a+8*b)/20 ∧ (17*a+8*b)/20 < 1/700 := by
  norm_num

theorem narrower (lo hi : ℝ) (hl : 4187/1000000 < lo)
    (hh : hi < -33985/1000000) : hi-lo < -38172/1000000 := by
  linarith

def crossCorrection (t : ℝ) : ℝ :=
  (767431/7316496)*(1+t^2) - 2*(36614846/166860925)*t

theorem tuned_bracket :
    0 < crossCorrection ((50446/100000 : ℝ)^2) ∧
    crossCorrection ((50447/100000 : ℝ)^2) < 0 := by
  norm_num [crossCorrection]

theorem cross_decreases (x y : ℝ) (h : x < y) (hy : y ≤ 1) :
    crossCorrection y < crossCorrection x := by
  have hneg : (767431/7316496 : ℝ)*(y+x) - 2*(36614846/166860925) < 0 := by
    linarith
  have hprod := mul_neg_of_pos_of_neg (sub_pos.mpr h) hneg
  unfold crossCorrection
  linarith

theorem tuned_radius :
    ∃ r : ℝ, r ∈ Set.Icc (50446/100000 : ℝ) (50447/100000) ∧
      crossCorrection (r^2) = 0 ∧
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → crossCorrection (s^2) = 0 → s = r := by
  have hc : Continuous (fun r : ℝ => crossCorrection (r^2)) := by
    unfold crossCorrection
    fun_prop
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc'
    (by norm_num : (50446/100000 : ℝ) ≤ 50447/100000) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (crossCorrection ((50447/100000 : ℝ)^2))
      (crossCorrection ((50446/100000 : ℝ)^2)) from
        ⟨tuned_bracket.2.le, tuned_bracket.1.le⟩)
  change crossCorrection (r^2) = 0 at he
  refine ⟨r, hr, he, ?_⟩
  intro s hs hs1 hz
  have hr0 : 0 < r := by linarith [hr.1]
  have hr1 : r ≤ 1 := by linarith [hr.2]
  rcases lt_trichotomy s r with h|h|h
  · have hlt := cross_decreases _ _ (show s^2 < r^2 by nlinarith) (by nlinarith)
    linarith
  · exact h
  · have hlt := cross_decreases _ _ (show r^2 < s^2 by nlinarith) (by nlinarith)
    linarith

-- t is the squared radius ratio. Normalize by the positive leading weight.
def ninth (t : ℝ) : ℝ :=
  (117593/95114448)*(1-t+t^2) +
  ((767431/7316496)*(-36614846/166860925) - 154733/74855235)*t

theorem ninth_identity (t : ℝ) :
    ninth t = ((117593/95114448)/(767431/7316496))*crossCorrection t -
      (36795260913861909871/1739972710443773005200)*t := by
  unfold ninth crossCorrection
  ring

theorem ninth_survives (t : ℝ) (ht : 0 < t) (h : crossCorrection t ≤ 0) :
    ninth t < -(21/1000)*t := by
  rw [ninth_identity]
  have hc := mul_nonpos_of_nonneg_of_nonpos
    (show (0 : ℝ) ≤ ((117593/95114448)/(767431/7316496)) by norm_num) h
  linarith

theorem eleventh_sign (a b c d t : ℝ)
    (ha : 0 < a) (hb : b < 0) (hc : 0 < c) (hd : d < 0) (ht : 0 < t) :
    (2*a*d*t^2 + c*b*t*(1+t^2))/(1+t) < 0 := by
  have h1 := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
    (show 0 < 2*a by positivity) hd) (show 0 < t^2 by positivity)
  have h2 := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hb) ht)
    (show 0 < 1+t^2 by positivity)
  exact div_neg_of_neg_of_pos (add_neg h1 h2) (by positivity)

end
end DeepThought.QuarterAudit
