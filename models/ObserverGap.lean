import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace DeepThought.ObserverGap

-- Half a turn is one unit. P is the available travel before the gap,
-- D the travel during it. The separation of two paths is a, then b.
theorem necessary (P D e a b : ℝ)
    (anchor : a ≤ 2*P) (before : a ≤ 2*e)
    (motion : b ≤ a + 2*D) (opposite : 1-2*e ≤ b) :
    1/2-e ≤ P+D ∧ 1/2-2*e ≤ D := by
  constructor <;> linarith

-- Symmetric paths reach ±a and then ±(1/2-e) under the same two readings.
theorem attainable (P D e : ℝ) (hp : 0 ≤ P) (he : 0 ≤ e) (small : e < 1/4)
    (reach : 1/2-e ≤ P+D) (cross : 1/2-2*e ≤ D) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ P ∧ a ≤ e ∧ 0 ≤ 1/2-e-a ∧ 1/2-e-a ≤ D := by
  by_cases h : P ≤ e
  · exact ⟨P, hp, le_rfl, h, by linarith, by linarith⟩
  · exact ⟨e, he, by linarith, le_rfl, by linarith, by linarith⟩

def safe (e P D : ℝ) : Prop := P+D < 1/2-e ∨ D < 1/2-2*e

-- A safe schedule with n gaps has strictly less than this much travel.
theorem budget (e : ℝ) (small : e < 1/4) (he : 0 ≤ e) (p : ℕ → ℝ) (start : p 0 = 0)
    (n : ℕ) (ok : ∀ i < n, safe e (p i) (p (i+1)-p i)) :
    p n < e + n*(1/2-2*e) ∨ n = 0 := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    left
    rw [Nat.cast_succ]
    have step := ok n (by omega)
    have prev := ih (fun i hi => ok i (by omega))
    rcases step with h | h
    · have hn : 0 ≤ (n:ℝ)*(1/2-2*e) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      linarith
    · rcases prev with hprev | hz
      · linarith
      · subst n
        simp only [Nat.cast_zero]
        linarith

end DeepThought.ObserverGap
