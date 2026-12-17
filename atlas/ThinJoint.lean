import SmoothJoint

namespace DeepThought.ThinJoint
open Finset
noncomputable section

/-- Uniform coordinate fibres and a Lipschitz bound control both extremes. -/
theorem fibreRange (x f L : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) (p : 0 ≤ L)
    (h : |f-1| ≤ L*(x^2+(1-x)^2)/2) :
    1-L/2 ≤ f ∧ f ≤ 1+L/2 := by
  have a : x^2 + (1-x)^2 ≤ 1 := by nlinarith
  have b := mul_le_mul_of_nonneg_left a p
  rw [abs_le] at h
  constructor <;> linarith

/-- Repair preserves the error budget against any nonnegative target,
even when the target and reconstructed parent masses differ. -/
theorem repair {n : ℕ} (a b c : Fin n → ℝ)
    (p : ∀ i, 0 ≤ b i)
    (hi : ∀ i, c i ≤ max (a i) 0)
    (mass : ∑ i, c i = ∑ i, a i) :
    ∑ i, |c i - b i| ≤ ∑ i, |a i - b i| := by
  have h : ∑ i, (|c i - b i| + c i) ≤ ∑ i, (|a i - b i| + a i) := by
    apply sum_le_sum
    intro i _
    rcases le_total 0 (a i) with ha | ha
    · have hc := hi i
      rw [max_eq_left ha] at hc
      rcases le_total (c i) (b i) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        linarith [neg_le_abs (a i - b i)]
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [le_abs_self (a i - b i)]
    · have hc := hi i
      rw [max_eq_right ha] at hc
      rw [abs_of_nonpos (sub_nonpos.mpr (hc.trans (p i))),
        abs_of_nonpos (sub_nonpos.mpr (ha.trans (p i)))]
      linarith
  rw [sum_add_distrib, sum_add_distrib, mass] at h
  exact le_of_add_le_add_right h

/-- Cost of a multiscale mismatch with detail size h * 16^(-r). -/
def cost : ℕ → ℝ
  | 0 => 0
  | n+1 => (1/16:ℝ)^(n+1) + cost n / 8

theorem budget (n : ℕ) : cost n = (1/8:ℝ)^n - (1/16:ℝ)^n := by
  induction n with
  | zero => norm_num [cost]
  | succ n ih =>
    rw [cost, ih, pow_succ, pow_succ]
    ring

/-- Squaring the contrast and paying only for mass touching the test region. -/
theorem localized (a m w : ℝ) (pm : 0 < m) (h : a^2 ≤ (3/m)*w) :
    m*a^2/3 ≤ w := by
  rw [div_mul_eq_mul_div, le_div_iff₀ pm] at h
  linarith

end
end DeepThought.ThinJoint
