import Mathlib
namespace DeepThought.FaultTime
open Real
noncomputable section

theorem atomCost (p q u g : ℝ) (hp : 2*u/3 ≤ p) (hu : 0 < u)
    (hq : 0 ≤ q) (diff : (p-q)^2 = (u*g)^2) :
    (√p - √q)^2 ≤ 3*u*g^2/2 := by
  have h : 2*u/3 ≤ (√p + √q)^2 := by
    nlinarith [sq_sqrt (show 0 ≤ p by linarith),
      mul_nonneg (sqrt_nonneg p) (sqrt_nonneg q)]
  have e : (√p - √q)^2 * (√p + √q)^2 = (u*g)^2 := by
    rw [← mul_pow, show (√p - √q)*(√p + √q) = p-q by
      nlinarith [sq_sqrt (show 0 ≤ p by linarith), sq_sqrt hq], diff]
  apply le_of_mul_le_mul_left _ hu
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (√p - √q))]

theorem repeated (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (t : ℕ) :
    2*(1-a^t) ≤ (t:ℝ)*(2*(1-a)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ha hb (n := t))) (sub_nonneg.mpr hb)]

theorem duration (t g : ℝ) (ht : 0 ≤ t) (d : ℕ)
    (need : 1/9 ≤ t*(3*g^2/2)) (cap : g^2 ≤ 1/(16:ℝ)^d) :
    2*(16:ℝ)^d/27 ≤ t := by
  have h := mul_le_mul_of_nonneg_left cap ht
  rw [← mul_div_assoc, mul_one] at h
  have e := (le_div_iff₀ (by positivity : (0:ℝ) < 16^d)).mp h
  nlinarith [mul_le_mul_of_nonneg_right need (by positivity : (0:ℝ) ≤ 16^d)]

theorem witness (p c : ℝ) (hp : 15/17 ≤ p) (hc : 1/2 ≤ c) :
    4/5 ≤ 19/20*p + 6/125 ∧ 1/3 < 19/20*c := by
  constructor <;> linarith

end
end DeepThought.FaultTime
