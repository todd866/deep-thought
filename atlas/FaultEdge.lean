import Mathlib
namespace DeepThought.FaultEdge
open Finset
noncomputable section

-- K is (1-z)^d, whose average is fixed by the observed moments.
theorem exclusion {I : Type} [Fintype I] (p D K : I → ℝ)
    (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (shared : 2/3 < ∑ i, p i * K i)
    (cap : ∀ i, D i + K i ≤ 1) : ∑ i, p i * D i < 1/3 := by
  have h := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (cap i) (pos i))
  simp only [mul_add, sum_add_distrib, mul_one, mass] at h
  linarith

theorem anchor (s u : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1/100)
    (hu : 0 ≤ u) (hu' : u ≤ s/10) :
    1/20 ≤ (1/50-u)/(1/3-s) ∧ (1/50-u)/(1/3-s) ≤ 1/10 := by
  have h : 0 < 1/3-s := by linarith
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> linarith

theorem tailGap (m : ℕ) (hm : 2 ≤ m) :
    (2:ℝ)/256^m < 1/(100*8^m) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : (200:ℝ) < 32^m :=
    lt_of_lt_of_le (by norm_num : (200:ℝ) < 32^2)
      (pow_le_pow_right₀ (by norm_num) hm)
  rw [show (256:ℝ) = 32*8 by norm_num, mul_pow]
  linarith [mul_lt_mul_of_pos_right h (by positivity : (0:ℝ) < 8^m)]

theorem crossing (a e : ℝ) (ha : a ≤ 2/3) (he : 0 ≤ e) (gap : 2*e < a) :
    1/3 < (1/3+a)*(1-2*e) := by
  nlinarith

end
end DeepThought.FaultEdge
