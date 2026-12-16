import TwistRecord
import Mathlib.Algebra.Order.Round

/-! At transverse coordinate 1, an unobserved change of the sampling time
by at most half a period can realise any prescribed phase. The offset may
depend on the desired reading at each sample. This is an adversarial
existence statement, with no probability law on clocks. -/
namespace DeepThought.WindingJitter
open Real TwistRecord
noncomputable section

def radius (n : ℤ) : ℝ := 1 / (2 * |(n : ℝ)|)

/-- Choose the nearest visit to phase w, measured in turns. -/
theorem hit {n : ℤ} (hn : n ≠ 0) (t w : ℝ) :
    ∃ u : ℝ, |u - t| ≤ radius n ∧ flow n 1 u 1 = Circle.exp (2 * π * w) := by
  have nz : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  let m := round ((n : ℝ) * t - w)
  refine ⟨(w + m) / n, ?_, ?_⟩
  · have e : (w + m) / n - t = -((n : ℝ) * t - w - m) / n := by
      field_simp
      ring
    rw [e, abs_div, abs_neg, radius, ← div_div]
    exact div_le_div_of_nonneg_right (abs_sub_round _) (abs_nonneg _)
  · rw [flow_formula, mul_one, mul_one, Circle.exp_eq_exp]
    refine ⟨m, ?_⟩
    field_simp

/-- At nominal time zero an opposite phase requires at least half a period. -/
theorem antipode {n : ℤ} (hn : n ≠ 0) {u : ℝ} (h : flow n 1 u 1 = Circle.exp π) :
    radius n ≤ |u| := by
  rw [flow_formula, mul_one, mul_one, Circle.exp_eq_exp] at h
  obtain ⟨k, hk⟩ := h
  have e : (n : ℝ) * u = 1 / 2 + k := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  have nz : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [radius, ← div_div, div_le_iff₀ (abs_pos.mpr nz), mul_comm, ← abs_mul, e]
  rcases le_or_gt 0 k with h | h
  · have : 0 ≤ (k : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    exact le_trans (by linarith) (neg_le_abs _)

/-- The least uniform time allowance for all nominal times and target phases. -/
theorem sharp {n : ℤ} (hn : n ≠ 0) (δ : ℝ) :
    (∀ t w : ℝ, ∃ u : ℝ, |u - t| ≤ δ ∧ flow n 1 u 1 = Circle.exp (2 * π * w)) ↔
      radius n ≤ δ := by
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := h 0 (1 / 2)
    rw [sub_zero] at hu
    rw [show 2 * π * (1 / 2) = π by ring] at he
    exact (antipode hn he).trans hu
  · intro h t w
    obtain ⟨u, hu, he⟩ := hit hn t w
    exact ⟨u, hu.trans h, he⟩

/-- Separated nominal samples stay in order, even for an infinite schedule.
Use indices in Fin k for a finite record. -/
theorem ordered {ι : Type*} [Preorder ι] {n : ℤ} (hn : n ≠ 0) (t w : ι → ℝ)
    (gap : ∀ i j, i < j → t i + 2 * radius n < t j) :
    ∃ u : ι → ℝ, StrictMono u ∧ ∀ i, |u i - t i| ≤ radius n ∧
      flow n 1 (u i) 1 = Circle.exp (2 * π * w i) := by
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice (fun i => hit hn (t i) (w i))
  refine ⟨u, ?_, hu⟩
  intro i j hij
  linarith [(abs_le.mp (hu i).1).2, (abs_le.mp (hu j).1).1, gap i j hij]

/-- The same trajectory can therefore fit every prescribed binary record. -/
theorem ordered_bits {ι : Type*} [Preorder ι] {n : ℤ} (hn : n ≠ 0) (t : ι → ℝ)
    (b : ι → Bool) (gap : ∀ i j, i < j → t i + 2 * radius n < t j) :
    ∃ u : ι → ℝ, StrictMono u ∧ ∀ i, |u i - t i| ≤ radius n ∧
      bit (flow n 1 (u i) 1) = b i := by
  obtain ⟨u, su, hu⟩ := ordered hn t (fun i => if b i then 0 else 1 / 2) gap
  refine ⟨u, su, fun i => ⟨(hu i).1, ?_⟩⟩
  rw [(hu i).2]
  cases b i
  · change bit (Circle.exp (2 * π * (1 / 2))) = false
    rw [show 2 * π * (1 / 2) = π by ring, opposite.2]
  · simpa using opposite.1

/-- Control: a single shared clock offset preserves every relative phase. -/
theorem common_offset (n : ℤ) (t s δ : ℝ) :
    flow n 1 (t + δ) 1 = flow n 1 (t - s) (flow n 1 (s + δ) 1) := by
  rw [← compose, show t - s + (s + δ) = t + δ by ring]

end
end DeepThought.WindingJitter
