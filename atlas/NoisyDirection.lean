import Mathlib
namespace DeepThought.NoisyDirection
open Finset
noncomputable section

-- Two encodings of the previous sign and two readout probabilities.
def mix (q x : ℝ) := q + (1-2*q)*x

theorem channel (q x y a b : ℝ) (hq : q ≤ 1/2)
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (a + (b-a)*mix q x) - (a + (b-a)*mix q y) ≤ 1-2*q := by
  have h : (b-a)*(x-y) ≤ 1 := by
    have e : |(b-a)*(x-y)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.mpr (by constructor <;> linarith)) (abs_nonneg _)
        (abs_le.mpr (by constructor <;> linarith))
    exact (abs_le.mp e).2
  unfold mix
  nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1-2*q by linarith)]

theorem rootBound (u v p r δ : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 ≤ p) (hr : 0 ≤ r) (h : p+r ≤ 1+δ) :
    (Real.sqrt (u*p) + Real.sqrt (v*r))^2 ≤ (u+v)*(1+δ) := by
  rw [Real.sqrt_mul hu,Real.sqrt_mul hv]
  have e : (Real.sqrt u*Real.sqrt p + Real.sqrt v*Real.sqrt r)^2 +
      (Real.sqrt u*Real.sqrt r - Real.sqrt v*Real.sqrt p)^2 =
      ((Real.sqrt u)^2+(Real.sqrt v)^2)*((Real.sqrt p)^2+(Real.sqrt r)^2) := by ring
  rw [Real.sq_sqrt hu,Real.sq_sqrt hv,Real.sq_sqrt hp,Real.sq_sqrt hr] at e
  exact le_trans ((le_add_of_nonneg_right (sq_nonneg _)).trans e.le)
    (mul_le_mul_of_nonneg_left h (add_nonneg hu hv))

theorem threshold {I : Type} [Fintype I] (w m : I → ℝ) (δ : ℝ)
    (hw : ∑ i, w i = 1) (hm : ∑ i, m i = 1)
    (h : ∀ i, (4/3:ℝ)*w i ≤ m i * (1+δ)) : 1/3 ≤ δ := by
  have e := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← mul_sum,← sum_mul,hw,hm] at e
  linarith

theorem correction (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1/3) :
    let x := (1/3-q)/(1-2*q)
    0 ≤ x ∧ x ≤ 1/2 ∧ mix q x = 1/3 := by
  have h : 0 < 1-2*q := by linarith
  refine ⟨div_nonneg (by linarith) h.le,(div_le_iff₀ h).mpr (by linarith),?_⟩
  dsimp [mix]
  rw [mul_div_cancel₀ _ h.ne']
  ring

end
end DeepThought.NoisyDirection
