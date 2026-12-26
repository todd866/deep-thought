import Mathlib
namespace DeepThought.FaultMargin
open Finset Real
noncomputable section

theorem small (x D K : ℝ) (hx : 0 ≤ x) (h : x ≤ 1)
    (hd : D ≤ x/2) (hk : K ≤ exp (-x)) : D + K ≤ 1 := by
  rw [exp_neg, inv_eq_one_div, le_div_iff₀ (exp_pos x)] at hk
  by_cases hp : 0 ≤ K
  · nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp x) hp,
      mul_nonneg hx (sub_nonneg.mpr h)]
  · linarith

theorem large (x y D K : ℝ) (hx : 1 ≤ x) (hy : y ≤ x/8)
    (hd : exp (-y)/2 ≤ 1-D) (hk : K ≤ exp (-x)) : D + K ≤ 1 := by
  have h : 2 ≤ exp (x-y) := by
    have a := add_one_le_exp ((x-y)/2)
    rw [show x-y = (x-y)/2 + (x-y)/2 by ring, exp_add]
    nlinarith [sq_nonneg (exp ((x-y)/2) - 23/16)]
  have b := mul_le_mul_of_nonneg_left h (exp_pos (-x)).le
  rw [← exp_add, show -x + (x-y) = -y by ring] at b
  linarith

theorem panel {I : Type} [Fintype I] (p D K : I → ℝ) (g : ℝ)
    (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (shared : 2/3 ≤ ∑ i, p i * K i)
    (cap : ∀ i, D i + K i ≤ 1+g) : ∑ i, p i * D i ≤ 1/3+g := by
  have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (cap i) (pos i))
  simp only [mul_add, sum_add_distrib, mul_one, ← sum_mul, mass] at h
  linarith

theorem sufficient (a e : ℝ) (ha : a ≤ 2/3) (he : 0 ≤ e) (gap : 4*e ≤ a) :
    1/3 + a/2 ≤ (1/3+a)*(1-2*e) := by
  nlinarith

end
end DeepThought.FaultMargin
