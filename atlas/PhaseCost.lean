import Mathlib
namespace DeepThought.PhaseCost
open Finset Real

theorem cell (d w x y : ℝ) (hd : 0 ≤ d) (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min d (w*x*y) ≤ √(d*w) * ((x+y)/2) := by
  have s : (min d (w*x*y))^2 ≤ d*(w*x*y) := by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) hd
  have t : d*(w*x*y) ≤ (√(d*w) * ((x+y)/2))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hd hw) (sq_nonneg (x-y))]
  exact le_of_sq_le_sq (s.trans t) (by positivity)

variable {I Z : Type*} [Fintype I] [Fintype Z]

theorem capped (d : ℝ) (hd : 0 ≤ d) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    min d (∑ i, f i) ≤ ∑ i, min d (f i) := by
  by_cases h : ∀ i, f i ≤ d
  · simpa [fun i => min_eq_right (h i)] using (min_le_right d (∑ i, f i))
  push Not at h
  obtain ⟨i,hi⟩ := h
  apply (min_le_left _ _).trans
  have u := single_le_sum (s := univ) (f := fun j => min d (f j))
    (fun j _ => le_min hd (hf j)) (mem_univ i)
  rwa [min_eq_left hi.le] at u

theorem square (d : ℝ) (hd : 0 ≤ d) (w : I → ℝ) (p q : I → Z → ℝ)
    (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    (hp : ∀ i z, 0 ≤ p i z) (hq : ∀ i z, 0 ≤ q i z)
    (sp : ∀ i, ∑ z, p i z = 1) (sq : ∀ i, ∑ z, q i z = 1) :
    (∑ z, min d (∑ i, w i*p i z*q i z))^2 ≤ (Fintype.card I : ℝ)*d := by
  have h : (∑ z, min d (∑ i, w i*p i z*q i z)) ≤ ∑ i, √(d*w i) := by
    refine (sum_le_sum (s := univ) fun z _ => capped d hd (fun i => w i*p i z*q i z)
      (fun i => mul_nonneg (mul_nonneg (hw i) (hp i z)) (hq i z))).trans ?_
    rw [sum_comm]
    apply sum_le_sum
    intro i _
    refine (sum_le_sum fun z _ => cell d _ _ _ hd (hw i) (hp i z) (hq i z)).trans ?_
    rw [← mul_sum, ← sum_div, sum_add_distrib, sp, sq]
    norm_num
  have hn := sum_nonneg (s := univ) fun z _ => le_min hd
    (sum_nonneg (s := univ) fun i _ => mul_nonneg (mul_nonneg (hw i) (hp i z)) (hq i z))
  apply (pow_le_pow_left₀ hn h 2).trans
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ => (1:ℝ)) (fun i => √(d*w i))
  simpa [fun i => Real.sq_sqrt (mul_nonneg hd (hw i)), ← mul_sum, sw] using cs

theorem rebalance (l h t : ℝ) (gap : l+2 ≤ h) (ht : t ≤ 1) :
    (l+1+t)^2 + (h-1)^2 ≤ (l+t)^2+h^2 := by nlinarith
end DeepThought.PhaseCost
