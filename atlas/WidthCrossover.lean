import Mathlib

namespace DeepThought.WidthCrossover

/-- Remaining deficit in units of the lower drift, then surplus potential
in units of the upper drift. A single unit accounts for a strict crossing. -/
noncomputable def clock (x p : ℝ) : ℝ := if x ≤ 0 then x else 1 + p

theorem advance {x y p q : ℝ} (mono : x ≤ y) (hq : 0 ≤ q)
    (low : y ≤ 0 → x + 1 ≤ y) (high : 0 < x → p + 1 ≤ q) :
    clock x p + 1 ≤ clock y q := by
  by_cases hy : y ≤ 0
  · simpa [clock, hy, mono.trans hy] using low hy
  by_cases hx : x ≤ 0
  · simp only [clock, ite_eq_left hx, ite_eq_right hy]
    linarith
  simp only [clock, ite_eq_right hx, ite_eq_right hy]
  linarith [high (lt_of_not_ge hx)]

theorem horizon (x p : ℕ → ℝ) (m : ℕ) (a b : ℝ)
    (start : -a ≤ clock (x 0) (p 0)) (finish : clock (x m) (p m) ≤ 1 + b)
    (step : ∀ i < m, x i ≤ x (i+1) ∧ 0 ≤ p (i+1) ∧
      (x (i+1) ≤ 0 → x i + 1 ≤ x (i+1)) ∧
      (0 < x i → p i + 1 ≤ p (i+1))) :
    (m : ℝ) ≤ a + 1 + b := by
  have bound : ∀ n ≤ m, (n : ℝ) - a ≤ clock (x n) (p n) := by
    intro n
    induction n with
    | zero => intro _; simpa using start
    | succ n ih =>
      intro hn
      obtain ⟨h, hq, lo, hi⟩ := step n hn
      have prev := ih (Nat.le_of_succ_le hn)
      push_cast
      linarith [advance h hq lo hi]
  linarith [bound m le_rfl]

end DeepThought.WidthCrossover
