import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace DeepThought.ObserverVelocity

-- At times s,t the lifted readings are v*s+a and v*t+b.
theorem prediction (s t e v a b : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (ha : -e ≤ a ∧ a ≤ e) (hb : -e ≤ b ∧ b ≤ e)
    (safe : e*t < (1/2-e)*s) :
    -1/2 < (v*t+b) - (v*s+a)*t/s ∧ (v*t+b) - (v*s+a)*t/s < 1/2 := by
  constructor <;> field_simp <;> nlinarith [mul_le_mul_of_nonneg_right ha.1 ht,
    mul_le_mul_of_nonneg_right ha.2 ht, mul_le_mul_of_nonneg_right hb.1 hs.le,
    mul_le_mul_of_nonneg_right hb.2 hs.le]

theorem collision (e s t : ℝ) (he : 0 < e) (small : e < 1/4)
    (late : 1/2-e ≤ t) (gap : (1/2-e)*s ≤ e*t) :
    ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ (∀ r : ℝ, 0 ≤ r → r ≤ s → 0 ≤ v*r ∧ v*r ≤ e) ∧
      v*t+e = 1/2 ∧ (-v)*t-e = -1/2 := by
  have ht : 0 < t := by linarith
  have pos : 0 < 1/2-e := by linarith
  refine ⟨(1/2-e)/t, div_pos pos ht, (div_le_one ht).mpr late, ?_, ?_, ?_⟩
  · intro r hr hrs
    refine ⟨mul_nonneg (div_pos pos ht).le hr, ?_⟩
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ ht).mpr ((mul_le_mul_of_nonneg_left hrs pos.le).trans gap)
  · rw [div_mul_cancel₀ _ ht.ne']
    linarith
  · rw [neg_mul, div_mul_cancel₀ _ ht.ne']
    linarith

theorem horizon (r c : ℝ) (hr : 1 < r) (hc : 0 < c) (p : ℕ → ℝ)
    (first : p 0 < c) (step : ∀ i, p (i+1) < c ∨ p (i+1) < r*p i)
    (n : ℕ) : p n < c*r^n := by
  induction n with
  | zero => simpa using first
  | succ n ih =>
    rcases step n with h | h
    · exact h.trans_le (le_mul_of_one_le_right hc.le (one_le_pow₀ hr.le))
    · rw [pow_succ, ← mul_assoc, mul_comm _ r]
      exact h.trans (mul_lt_mul_of_pos_left ih (by linarith))

end DeepThought.ObserverVelocity
