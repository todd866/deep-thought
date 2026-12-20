import Mathlib
noncomputable section
namespace DeepThought.PhaseODE
open Real

def amp (t : ℝ) := exp (log 2 / 2 * t) / √99
def plus (ω t : ℝ) := ω*t + arctan (amp t)
def minus (ω t : ℝ) := ω*t - arctan (amp t)

theorem half (t : ℝ) : HasDerivAt (fun s => arctan (amp s))
    (log 2 / 2 * amp t / (1 + amp t ^ 2)) t := by
  have h := (((hasDerivAt_id' t).const_mul (log 2 / 2)).exp.div_const (√99)).arctan
  convert h using 1 <;> simp only [amp]; ring

theorem sine (ω t : ℝ) : sin (plus ω t - minus ω t) = 2*amp t/(1+amp t^2) := by
  rw [show plus ω t - minus ω t = 2*arctan (amp t) by unfold plus minus; ring,
      sin_two_mul,sin_arctan,cos_arctan]
  have p : 0 < 1 + amp t ^ 2 := by positivity
  field_simp
  rw [sq_sqrt p.le]

theorem dynamics (ω t : ℝ) :
    HasDerivAt (plus ω) (ω + log 2 / 4 * sin (plus ω t - minus ω t)) t ∧
    HasDerivAt (minus ω) (ω + log 2 / 4 * sin (minus ω t - plus ω t)) t := by
  rw [show minus ω t - plus ω t = -(plus ω t - minus ω t) by ring,sin_neg,sine]
  have h := (hasDerivAt_id' t).const_mul ω
  constructor
  · convert h.add (half t) using 1 <;> first | rfl | ring
  · convert h.sub (half t) using 1 <;> first | rfl | ring

def r (n : ℕ) : ℝ := 2^n / (99 + 2^n)

theorem sample (ω : ℝ) (n : ℕ) :
    cos (plus ω n - minus ω n) = 1 - 2*r n := by
  have a : amp n ^ 2 = 2^n/99 := by
    unfold amp
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 99),← exp_nat_mul]
    rw [show (↑(2:ℕ):ℝ) * (log 2 / 2 * n) = n * log 2 by push_cast; ring,
      exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  rw [show plus ω n - minus ω n = 2*arctan (amp n) by unfold plus minus; ring,
    cos_two_mul,cos_arctan,one_div,inv_pow,sq_sqrt (by positivity),a]
  unfold r
  field_simp
  ring

end DeepThought.PhaseODE
