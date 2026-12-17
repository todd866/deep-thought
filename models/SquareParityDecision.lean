import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace DeepThought.SquareParityDecision
open Finset

variable {W Z : Type} [Fintype W] [Nonempty W] [Fintype Z]

/-- For noise z, the channel permutes uniform inputs. A decoder reverses
the received label with probability d at the received word. -/
def accuracy (channel : Z → Equiv.Perm W) (p : Z → ℝ) (flip : Z → Bool)
    (d : W → ℝ) : ℝ :=
  (∑ z, p z * ∑ x, if flip z then d (channel z x) else 1 - d (channel z x)) /
    Fintype.card W

theorem reduction (channel : Z → Equiv.Perm W) (p : Z → ℝ) (flip : Z → Bool)
    (d : W → ℝ) (total : ∑ z, p z = 1) :
    let q := ∑ z, if flip z then p z else 0
    let a := (∑ x, d x) / Fintype.card W
    accuracy channel p flip d = q*a + (1-q)*(1-a) := by
  let q := ∑ z, if flip z then p z else 0
  let n := (Fintype.card W : ℝ)
  let s := ∑ x, d x
  have hn : n ≠ 0 := by unfold n; exact_mod_cast Fintype.card_ne_zero
  have eq (z : Z) :
      p z * (∑ x, if flip z then d (channel z x) else 1 - d (channel z x)) =
      (if flip z then p z else 0)*s + (p z - (if flip z then p z else 0))*(n-s) := by
    cases h : flip z <;> simp [s, n, sum_sub_distrib, Equiv.sum_comp]
  change _ = q*(s/n)+(1-q)*(1-s/n)
  unfold accuracy
  simp_rw [eq]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, total]
  change (q*s+(1-q)*(n-s))/n = _
  field_simp

theorem optimal (channel : Z → Equiv.Perm W) (p : Z → ℝ) (flip : Z → Bool)
    (total : ∑ z, p z = 1) :
    let q := ∑ z, if flip z then p z else 0
    (∀ d : W → ℝ, (∀ x, 0 ≤ d x ∧ d x ≤ 1) →
      accuracy channel p flip d ≤ max q (1-q)) ∧
    (∃ b : Bool, accuracy channel p flip (fun _ => if b then 1 else 0) = max q (1-q)) := by
  intro q
  have hn : (0:ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  constructor
  · intro d hd
    rw [reduction channel p flip d total]
    have ha := div_nonneg (sum_nonneg (s := univ) (fun x _ => (hd x).1)) hn.le
    have hb : (∑ x, d x) / Fintype.card W ≤ 1 := by
      apply (div_le_iff₀ hn).mpr
      simpa using (sum_le_sum (s := univ) (fun x _ => (hd x).2))
    exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left q (1-q)) ha)
      (mul_le_mul_of_nonneg_right (le_max_right q (1-q)) (sub_nonneg.mpr hb)))
      (by apply le_of_eq; ring)
  · rcases le_total q (1-q) with h|h
    · refine ⟨false, ?_⟩
      rw [reduction channel p flip _ total, max_eq_right h]
      simp [q]
    · refine ⟨true, ?_⟩
      rw [reduction channel p flip _ total, max_eq_left h]
      simp [q, hn.ne']

end DeepThought.SquareParityDecision
end
