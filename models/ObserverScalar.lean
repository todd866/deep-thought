import ObserverBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace DeepThought.ObserverScalar
open Real Finset ObserverPrecision

theorem strobe (a h : ℝ) (n : ℕ) :
    (2+h ≤ single a (π/2+n*(2*π)) ↔ h ≤ a) := by
  simp [single, sin_add_nat_mul_two_pi]

theorem archiveEntropy {ι : Type} [Fintype ι] (q : ι → ℝ) (p : ℝ) (k : ℕ)
    (hp : 0 < p) (nonneg : ∀ i, 0 ≤ q i) (total : ∑ i, q i = 1)
    (cap : ∀ i, q i*p ≤ (1/2:ℝ)^k) :
    (k:ℝ)*log 2 + log p ≤ ∑ i, -(q i * log (q i)) := by
  calc
    _ = ∑ i, q i*((k:ℝ)*log 2 + log p) := by rw [← sum_mul,total,one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rcases (nonneg i).eq_or_lt with h|h
      · simp [← h]
      have z := Real.log_le_log (mul_pos h hp) (cap i)
      rw [Real.log_mul h.ne' hp.ne', Real.log_pow,
        Real.log_div (by norm_num) (by norm_num), Real.log_one] at z
      have u : (k:ℝ)*log 2 + log p ≤ -log (q i) := by linarith
      simpa using mul_le_mul_of_nonneg_left u h.le

theorem robustConstant {R : Type} (δ : ℝ) (hd : 0 < δ)
    (task : ℝ → R) (decode : (ℝ → ℝ) → R)
    (safe : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ y : ℝ → ℝ,
      (∀ t, |y t - single a t| ≤ δ) → decode y = task a)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : task x = task 0 := by
  have mask (a c : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : |c-a| ≤ δ) :
      decode (single c) = task a := by
    apply safe a ha
    intro t
    rw [show single c t - single a t = (c-a)*sin t^2 by unfold single; ring,
      abs_mul, abs_of_nonneg (sq_nonneg (sin t))]
    exact (mul_le_of_le_one_right (abs_nonneg _) (show sin t^2 ≤ 1 by
      nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)])).trans hc
  have walk (n : ℕ) : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a ≤ n*(2*δ) → task a = task 0 := by
    induction n with
    | zero =>
      intro a ha _ h
      simp at h
      rw [le_antisymm h ha]
    | succ n ih =>
      intro a ha hb h
      push_cast at h
      by_cases e : a ≤ 2*δ
      · exact (mask a (a/2) ⟨ha,hb⟩ (by rw [abs_le]; constructor <;> linarith)).symm.trans
          (mask 0 (a/2) (by simp) (by rw [abs_le]; constructor <;> linarith))
      · have b : a-2*δ ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
        rw [← mask a (a-δ) ⟨ha,hb⟩ (by rw [abs_le]; constructor <;> linarith),
          mask (a-2*δ) (a-δ) b (by rw [abs_le]; constructor <;> linarith)]
        exact ih _ b.1 b.2 (by linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (x/(2*δ))
  exact walk n x hx.1 hx.2 ((div_lt_iff₀ (by positivity : 0 < 2*δ)).mp hn).le

end DeepThought.ObserverScalar
