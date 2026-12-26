import Mathlib
namespace DeepThought.FaultWidth
open Real
noncomputable section

theorem rootLoss (p q b : ℝ) :
    (√p - √q)^2 ≤ 2*((√p - √b)^2 + (√q - √b)^2) := by
  nlinarith [sq_nonneg (√p + √q - 2*√b)]

theorem projection {I : Type} [Fintype I] (p q b : I → ℝ) (tail : ℝ)
    (hp : ∑ i, (√(p i) - √(b i))^2 ≤ tail)
    (hq : ∑ i, (√(q i) - √(b i))^2 ≤ tail) :
    ∑ i, (√(p i) - √(q i))^2 ≤ 4*tail := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => rootLoss (p i) (q i) (b i))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  linarith

theorem deadline (t x : ℝ) (need : 1/9 ≤ t*(8*exp (-x))) :
    exp x ≤ 72*t := by
  rw [exp_neg, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (exp_pos x)] at need
  linarith

theorem orient (a b : ℝ) :
    b ≤ |a+b| ∨ b ≤ |a-b| := by
  by_cases h : 0 ≤ a
  · left
    linarith [le_abs_self (a+b)]
  · right
    linarith [neg_le_abs (a-b)]

theorem commonMean :
    (19:ℝ)/20*(1/50) + (3/2000 + 1/2000)*(1/2) = 1/50 := by
  norm_num

theorem capped (R e x y : ℝ) (ideal : R/500 ≤ |x|)
    (err : |x-y| ≤ 2*e) (budget : 2*e ≤ R/1000) :
    R/1000 ≤ |y| := by
  have h := abs_add_le (x-y) y
  rw [sub_add_cancel] at h
  linarith

end
end DeepThought.FaultWidth
