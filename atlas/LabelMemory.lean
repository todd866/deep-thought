import Mathlib
namespace DeepThought.LabelMemory
open Finset
noncomputable section

-- Squared root-sum of the two diagonal cells at a fixed visible configuration.
theorem markov (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (Real.sqrt (a*p) + Real.sqrt (b*(1-p)))^2 ≤ a+b := by
  rw [Real.sqrt_mul ha,Real.sqrt_mul hb]
  have hc := sq_nonneg (Real.sqrt a * Real.sqrt (1-p) - Real.sqrt b * Real.sqrt p)
  have e : (Real.sqrt a * Real.sqrt p + Real.sqrt b * Real.sqrt (1-p))^2 +
      (Real.sqrt a * Real.sqrt (1-p) - Real.sqrt b * Real.sqrt p)^2 =
      (Real.sqrt a)^2 * ((Real.sqrt p)^2 + (Real.sqrt (1-p))^2) +
      (Real.sqrt b)^2 * ((Real.sqrt p)^2 + (Real.sqrt (1-p))^2) := by ring
  rw [Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hp,Real.sq_sqrt (by linarith : 0 ≤ 1-p)] at e
  linarith

theorem target (a b w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (total : a+b = 2*w/3) (lo : 2*w/9 ≤ a) (hi : a ≤ 4*w/9) :
    (17/15:ℝ)^2*w ≤ (Real.sqrt a + Real.sqrt b)^2 := by
  have h : 8*w^2/81 ≤ a*b := by
    rw [show b = 2*w/3-a by linarith]
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have r : 14*w/45 ≤ Real.sqrt (a*b) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg w]
  rw [Real.sqrt_mul ha] at r
  nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb]

theorem localGap (a b c d w m : ℝ)
    (source : (17/15:ℝ)^2*w ≤ (a+b)^2)
    (model : (c+d)^2 ≤ m) :
    (17/15:ℝ)*(2/15)*w - (2/15)*m ≤ 2*((a-c)^2+(b-d)^2) := by
  nlinarith [sq_nonneg (15*(a+b)-17*(c+d)),sq_nonneg ((a-c)-(b-d))]

theorem totalGap {I : Type} [Fintype I] (w m E : I → ℝ)
    (hw : ∑ i, w i = 1) (hm : ∑ i, m i = 1)
    (h : ∀ i, (17/15:ℝ)*(2/15)*w i - (2/15)*m i ≤ 2*E i)
    (aff : ℝ) (he : ∑ i, E i ≤ 2-2*aff) : aff ≤ 224/225 := by
  have e := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,hw,hm] at e
  linarith

end
end DeepThought.LabelMemory
