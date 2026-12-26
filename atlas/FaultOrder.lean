import Mathlib
namespace DeepThought.FaultOrder
open Finset
noncomputable section

-- A polynomial peaked at zero and a distinguishability score cannot both be large.
theorem trade (D K z r L : ℝ) (hd : 0 ≤ D) (hd' : D ≤ 1)
    (hk : 0 ≤ K) (hk' : K ≤ 1) (hr : 0 ≤ r)
    (cap : D ≤ r*z) (peak : z*K ≤ L) : D + K ≤ 1 + r*L := by
  have e := mul_le_mul_of_nonneg_right cap hk
  nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hk'),
    mul_le_mul_of_nonneg_left peak hr]

theorem panelLower {I : Type} [Fintype I] (p D K : I → ℝ)
    (r L : ℝ) (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (signal : 1/3 ≤ ∑ i, p i * D i)
    (shared : 4/5 ≤ ∑ i, p i * K i)
    (cap : ∀ i, D i + K i ≤ 1 + r*L) : 2/15 ≤ r*L := by
  have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (cap i) (pos i))
  simp only [mul_add, sum_add_distrib, mul_one, ← sum_mul, mass] at h
  linarith

theorem quartic (r t : ℝ) (ht : 0 < t) (h : 2/15 ≤ r*(1/t^2)) :
    (4/225)*t^4 ≤ r^2 := by
  rw [← mul_div_assoc,mul_one] at h
  have e := (le_div_iff₀ (sq_pos_of_pos ht)).mp h
  have := pow_le_pow_left₀ (by positivity) e 2
  nlinarith

theorem ratio (j r : ℝ) (hj : 1 ≤ j) (hr : r*(201*j^2-1) ≤ 2) :
    r*j^2 ≤ 1/100 := by
  by_cases h : 0 ≤ r
  · nlinarith [mul_nonneg h (show 0 ≤ j^2-1 by nlinarith)]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg j)]

theorem atom (s : ℝ) (hs : 0 ≤ s) (h : s ≤ 1/50) :
    4/5 ≤ (9/10)/(1+s) := by
  rw [le_div_iff₀ (by linarith : 0 < 1+s)]
  linarith

end
end DeepThought.FaultOrder
