import Mathlib

/-! Timing alphabets inside a common window. All times are in the same units.
A staggered receiver is a separate control. No biological premises are inferred. -/
namespace DeepThought.CoherenceSpan

def Fits (span openTime dwell : ℝ) (n : ℕ) (t : ℕ → ℝ) : Prop :=
  span ≤ t 0 ∧ (∀ i, i < n → t i + dwell ≤ t (i+1)) ∧ t n ≤ openTime

theorem elapsedBound {span openTime dwell : ℝ} {n : ℕ} {t : ℕ → ℝ}
    (h : Fits span openTime dwell n t) (j : ℕ) (hj : j ≤ n) :
    span + j*dwell ≤ t j := by
  induction j with
  | zero => simpa using h.1
  | succ j ih =>
    have step := h.2.1 j hj
    have prev := ih (by omega)
    push_cast
    linarith

theorem exactWindow (span openTime dwell : ℝ) (n : ℕ) :
    (∃ t, Fits span openTime dwell n t) ↔ span + n*dwell ≤ openTime := by
  constructor
  · rintro ⟨t,h⟩
    exact le_trans (elapsedBound h n (le_refl _)) h.2.2
  · intro h
    refine ⟨fun i => span+i*dwell, by simp, ?_, h⟩
    intro i _
    push_cast
    linarith

theorem common {delay span start finish gate : ℝ} (ha : 0 ≤ delay)
    (hb : delay ≤ span) (hs : span ≤ start) (he : finish ≤ gate) :
    delay ≤ start ∧ finish ≤ delay + gate := by
  exact ⟨le_trans hb hs, by linarith⟩

theorem capacity {m k r : ℕ} (code : Fin m → (Fin r → Fin k))
    (inj : Function.Injective code) : m ≤ k^r := by
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj

theorem period {m k r n : ℕ} {span q period dwell : ℝ} {t : ℕ → ℝ}
    (code : Fin m → (Fin r → Fin k)) (inj : Function.Injective code)
    (few : ∀ j : ℕ, j < n → j^r < m)
    (h : Fits span (q*period) dwell k t) (hd : 0 < dwell) (hq : 0 < q) :
    (span+n*dwell)/q ≤ period := by
  have hn : n ≤ k := le_of_not_gt (fun hk => (few k hk).not_ge (capacity code inj))
  have hk := (exactWindow _ _ _ _).mp ⟨t,h⟩
  have hh : (n:ℝ) ≤ k := by exact_mod_cast hn
  rw [div_le_iff₀ hq]
  nlinarith

theorem movingWindow (delay gate dwell : ℝ) (n : ℕ) :
    (∃ t, Fits delay (delay+gate) dwell n t) ↔ n*dwell ≤ gate := by
  rw [exactWindow]
  simp

theorem sixteenOne : ∀ j : ℕ, j < 16 → j^1 < 16 := by simp
theorem sixteenTwo : ∀ j : ℕ, j < 4 → j^2 < 16 := by
  intro j hj
  interval_cases j <;> decide
theorem sixteenFour : ∀ j : ℕ, j < 2 → j^4 < 16 := by
  intro j hj
  interval_cases j <;> decide

end DeepThought.CoherenceSpan
