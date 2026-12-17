import ObserverDither
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace DeepThought.ObserverDitherDesign
open ObserverDither Finset

-- A common perturbation distinguishes 1 from 3 just on [-3,-1).
def fires (x u : ℝ) : Prop := 0 ≤ x+u

theorem informative (u : ℝ) :
    (¬(fires 1 u ↔ fires 3 u)) ↔ -3 ≤ u ∧ u < -1 := by
  unfold fires
  constructor
  · intro h
    by_contra! bad
    apply h
    constructor
    · intro; linarith
    · intro g
      have := bad (by linarith)
      linarith
  · rintro ⟨a,b⟩ h
    have := h.mpr (by linarith)
    linarith

theorem marginal (r : ℝ) : quiet 1 r - quiet 3 r ≤ 1/3 := by
  have h := (optimal r).1
  unfold accuracy at h
  linarith

-- Each row is a coupled pair of potential transcripts, with any
-- additional decoder coins shared. The event flags mark informative ticks.
theorem budget {W : Type} [Fintype W] (n : ℕ) (mass win : W → ℝ)
    (flags : W → Fin n → ℝ) (total : ∑ w, mass w = 1)
    (limit : ∀ i, ∑ w, mass w * flags w i ≤ 1/3)
    (pointwise : ∀ w, mass w * win w ≤ mass w / 2 +
      (∑ i, mass w * flags w i)/2) :
    ∑ w, mass w * win w ≤ 1/2+(n:ℝ)/6 := by
  have h := sum_le_sum (s := univ) fun w _ => pointwise w
  rw [sum_add_distrib, ← sum_div, total, ← sum_div, sum_comm] at h
  have g := sum_le_sum (s := univ) fun i _ => limit i
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at g
  linarith

theorem strata (u : ℝ) (lo : 0 ≤ u) (hi : u < 2) :
    ¬ fires 1 (u-3) ∧ fires 1 (u-1) ∧ fires 1 (u+1) ∧
    fires 3 (u-3) ∧ fires 3 (u-1) ∧ fires 3 (u+1) := by
  unfold fires
  constructor
  · intro; linarith
  · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

-- qk is the probability of exactly k informative ticks out of three.
theorem pairwise (q0 q1 q2 q3 : ℝ) (h3 : 0 ≤ q3) (h2 : 0 ≤ q2)
    (total : q0+q1+q2+q3 = 1) (first : q1+2*q2+3*q3 = 1)
    (second : q2+3*q3 = 1/3) :
    5/6 ≤ 1-q0/2 ∧ 1-q0/2 ≤ 8/9 := by
  constructor <;> linarith

end DeepThought.ObserverDitherDesign
