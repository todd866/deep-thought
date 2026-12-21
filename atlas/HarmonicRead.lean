import SineClock
import LocalPhaseRepair
namespace DeepThought.HarmonicRead
open Real DeepThought.SineClock DeepThought.LocalPhaseRepair DeepThought.ShortPeriods
open DeepThought.PhaseDeadline
noncomputable section
variable {p : ℕ}

def readout (p : ℕ) (x : ℝ) : State p :=
  fun j => ↑((3:ℝ)^j.val * x / (2*π*p))

theorem harmonic {j : ℕ} (l : j < width p) (hp : 3 ≤ p) :
    (3 : ℝ)^j * 3 ≤ p := by
  have a := Nat.pow_log_le_self 3 (by omega : p ≠ 0)
  have b := (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 3) l).trans a
  rw [pow_succ] at b
  exact_mod_cast b

theorem accurate (hp : 3 ≤ p) {x : ℝ} {n : ℕ} (h : |x - n*(2*π)| ≤ 1/2) :
    dist (readout p x) (code p n) < 3/100 := by
  apply (dist_pi_lt_iff (by norm_num)).mpr
  intro j
  have a := harmonic j.isLt hp
  have pp : 0 < (p : ℝ) := by positivity
  have pos : 0 < (3:ℝ)^j.val := by positivity
  have lim : |(3:ℝ)^j.val * (x - n*(2*π)) / (2*π*p)| < 3/100 := by
    rw [abs_div,abs_mul,abs_of_pos pos,abs_of_pos (by positivity : 0 < 2*π*(p:ℝ)),
      div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h pos.le,
      mul_lt_mul_of_pos_right pi_gt_three pp]
  rw [dist_eq_norm]
  simp only [readout,DeepThought.LocalPhaseRepair.code,step,Pi.smul_apply,unit,← AddCircle.coe_nsmul,nsmul_eq_mul,
    ← AddCircle.coe_sub,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (3:ℝ)^j.val * x / (2*π*p) - n * (3^j.val * (1/(p:ℝ))) =
    3^j.val * (x - n*(2*π)) / (2*π*p) by field_simp]
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by rw [abs_one]; linarith)]
  exact lim

theorem passive (hp : 3 ≤ p) (x : ℕ → ℝ) (y : ℕ → State p)
    (init : |x 0| ≤ 1/2) (err : ∀ n, |x (n+1) - move (x n)| ≤ 1/8)
    (sensor : ∀ n, dist (y n) (readout p (x n)) ≤ 1/50) (n : ℕ) :
    decode (y n) = n % p := by
  apply recover hp
  linarith [dist_triangle (y n) (readout p (x n)) (code p n),
    sensor n,accurate hp (tracks x init err n)]
end
end DeepThought.HarmonicRead
