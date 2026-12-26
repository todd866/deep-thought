import Mathlib
namespace DeepThought.SharedFault
noncomputable section
open Finset

def clip (x : ℝ) := max (-1) (min 1 (2*x))

theorem witness (x : ℝ) : 2*x-x^2 ≤ clip x := by
  unfold clip
  exact le_trans (le_min (by nlinarith [sq_nonneg (x-1)]) (by nlinarith [sq_nonneg x]))
    (le_max_right _ _)

theorem odd (x : ℝ) : clip (-x) = -clip x := by
  unfold clip
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem guarantee {I : Type} [Fintype I] (p x : I → ℝ)
    (pos : ∀ i, 0 ≤ p i)
    (mean : ∑ i, p i * x i = 1/3)
    (second : ∑ i, p i * (x i)^2 ≤ 1/3) :
    1/3 ≤ ∑ i, p i * clip (x i) := by
  have h := sum_le_sum (s := univ)
    (fun i _ => mul_le_mul_of_nonneg_left (witness (x i)) (pos i))
  simp only [mul_sub,show ∀ a b : ℝ, a*(2*b) = 2*(a*b) from fun a b => by ring,
    sum_sub_distrib,← mul_sum] at h
  linarith

theorem panel (b c n : ℝ) (hn : 0 < n) (hb : 0 < b)
    (size : 1-c ≤ n*(3*b^2-c)) :
    ((1+(n-1)*c)/n)/(3*b)^2 ≤ 1/3 := by
  rw [div_le_iff₀ (by positivity), div_le_iff₀ hn]
  linarith

theorem mixture (b c : ℝ) (hb : 0 < b) (hc : 3*b^2 ≤ c) :
    let w := b^2/c
    let z := c/b
    w*z = b ∧ w*z^2 = c ∧ w ≤ 1/3 := by
  have h : 0 < c := by nlinarith [sq_pos_of_pos hb]
  dsimp only
  refine ⟨?_,?_,(div_le_iff₀ h).mpr (by linarith)⟩ <;> field_simp

theorem strictCap (w d : ℝ) (hw : w ≤ 1/3) (hd : d < 1) (lo : 0 ≤ d) :
    w*d < 1/3 := by nlinarith

end
end DeepThought.SharedFault
