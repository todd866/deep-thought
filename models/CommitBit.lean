import CommitArc
import Mathlib.Analysis.Complex.Basic

/-! Record the horizontal coordinate with absolute error ε, together
with one exact bit specifying which semicircle. The decoder chooses
the midpoint of the chord joining the extreme possible points. -/
namespace DeepThought.CommitBit
open CommitArc
noncomputable section

def bit (z : ℂ) : Bool := decide (0 ≤ z.im)

def decode (r ε t : ℝ) (b : Bool) : ℂ :=
  let l := max (-r) (t-ε)
  let u := min r (t+ε)
  let y := (height r l + height r u)/2
  ⟨(l+u)/2, if b then y else -y⟩

def error (r ε : ℝ) := √(r * min ε r)

def Guarantees (r ε w : ℝ) (g : ℝ → Bool → ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ = r → ∀ t : ℝ, |t-z.re| ≤ ε → ‖g t (bit z)-z‖ ≤ w

theorem distance (a b : ℂ) :
    ‖a-b‖^2 = (a.re-b.re)^2 + (a.im-b.im)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pow_two, pow_two]

theorem abs_height (z : ℂ) (v : ℝ) :
    ((if bit z then v else -v) - z.im)^2 = (|z.im| - v)^2 := by
  by_cases h : 0 ≤ z.im
  · simp only [bit, decide_eq_true h, ↓reduceIte, abs_of_nonneg h]
    ring
  · simp only [bit, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, abs_of_neg (lt_of_not_ge h)]
    ring

theorem upper {r ε : ℝ} (hr : 0 ≤ r) (he : 0 ≤ ε) :
    Guarantees r ε (error r ε) (decode r ε) := by
  intro z hz t ht
  let l := max (-r) (t-ε)
  let u := min r (t+ε)
  have hc : z.re^2 + |z.im|^2 = r^2 := by
    rw [sq_abs, ← hz, Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  have hx : |z.re| ≤ r := (Complex.abs_re_le_norm z).trans hz.le
  have hl : l ≤ z.re := max_le (abs_le.mp hx).1 (by linarith [(abs_le.mp ht).2])
  have hu : z.re ≤ u := le_min (abs_le.mp hx).2 (by linarith [(abs_le.mp ht).1])
  have a := on_arc (abs_le.mpr (show -r ≤ l ∧ l ≤ r from
    ⟨le_max_left _ _, hl.trans (abs_le.mp hx).2⟩))
  have b := on_arc (abs_le.mpr (show -r ≤ u ∧ u ≤ r from
    ⟨(abs_le.mp hx).1.trans hu, min_le_left _ _⟩))
  have ha : 0 ≤ height r l := Real.sqrt_nonneg _
  have hb : 0 ≤ height r u := Real.sqrt_nonneg _
  have inside := enclosed ha hb (abs_nonneg _) a b hc hl hu
  have diam := chord hr ha hb a b (hl.trans hu)
  have span : u-l ≤ 2 * min ε r := by
    rcases le_total ε r with h | h
    · rw [min_eq_left h]
      linarith [show u ≤ t+ε from min_le_right _ _, show t-ε ≤ l from le_max_right _ _]
    · rw [min_eq_right h]
      linarith [show u ≤ r from min_le_left _ _, show -r ≤ l from le_max_left _ _]
  have hsq : ‖decode r ε t (bit z) - z‖^2 ≤ (error r ε)^2 := by
    rw [distance, error, Real.sq_sqrt (mul_nonneg hr (le_min he hr))]
    change ((l+u)/2-z.re)^2 +
      ((if bit z then (height r l+height r u)/2 else -((height r l+height r u)/2))-z.im)^2 ≤ _
    rw [abs_height, sub_sq_comm ((l+u)/2) z.re]
    linarith [mul_le_mul_of_nonneg_left span hr]
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

theorem exact (z : ℂ) : decode ‖z‖ 0 z.re (bit z) = z := by
  have a := upper (norm_nonneg z) (le_refl (0:ℝ)) z rfl z.re (by simp)
  simpa [error, min_eq_left (norm_nonneg z), sub_eq_zero] using a

end
end DeepThought.CommitBit
