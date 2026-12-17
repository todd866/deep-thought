import SquareParityDecision
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Order.SymmDiff

noncomputable section
namespace DeepThought.SquareParityXor
open Finset DeepThought.SquareParityDecision
open scoped symmDiff

variable {α : Type} [DecidableEq α]

def toggle (e : Finset α) : Equiv.Perm (Finset α) where
  toFun x := x ∆ e
  invFun x := x ∆ e
  left_inv x := by simp
  right_inv x := by simp

theorem flips (x e : Finset α) :
    (toggle e x).card % 2 ≠ x.card % 2 ↔ e.card % 2 = 1 := by
  change (x ∆ e).card % 2 ≠ _ ↔ _
  have dis : Disjoint (x \ e) (e \ x) := by
    exact disjoint_left.mpr fun _ hx he => (mem_sdiff.mp hx).2 (mem_sdiff.mp he).1
  rw [symmDiff_def]
  change ((x \ e) ∪ (e \ x)).card % 2 ≠ _ ↔ _
  rw [card_union_of_disjoint dis]
  have a := card_sdiff_add_card_inter x e
  have b := card_sdiff_add_card_inter e x
  rw [inter_comm e x] at b
  omega

variable [Fintype α]

def score (p d : Finset α → ℝ) : ℝ :=
  (∑ e, p e * ∑ x, if (toggle e x).card % 2 ≠ x.card % 2 then
      d (toggle e x) else 1 - d (toggle e x)) / Fintype.card (Finset α)

theorem xor_optimal (p : Finset α → ℝ) (total : ∑ e, p e = 1) :
    let q := ∑ e, if e.card % 2 = 1 then p e else 0
    (∀ d : Finset α → ℝ, (∀ x, 0 ≤ d x ∧ d x ≤ 1) → score p d ≤ max q (1-q)) ∧
    (∃ b : Bool, score p (fun _ => if b then 1 else 0) = max q (1-q)) := by
  simpa only [score, flips, accuracy, decide_eq_true_eq] using
    optimal toggle p (fun e => decide (e.card % 2 = 1)) total

theorem count_moment (p : Finset α → ℝ) (j : ℕ)
    (marginal : ∀ t : Finset α, t.card = j →
      (∑ e : Finset α, if t ⊆ e then p e else 0) = 1 / (100:ℝ)^j) :
    (∑ e : Finset α, p e * (e.card.choose j : ℝ)) =
      ((Fintype.card α).choose j : ℝ) / 100^j := by
  let all := powersetCard j (univ : Finset α)
  have row (e : Finset α) :
      p e * (e.card.choose j : ℝ) = ∑ t ∈ all, if t ⊆ e then p e else 0 := by
    have h : all.filter (fun t => t ⊆ e) = powersetCard j e := by
      ext t
      simp [all, mem_powersetCard, and_comm]
    rw [← sum_filter, h, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
  simp_rw [row]
  rw [sum_comm]
  calc
    _ = ∑ _t ∈ all, 1 / (100:ℝ)^j :=
      sum_congr rfl fun t ht => marginal t (mem_powersetCard.mp ht).2
    _ = _ := by simp [all, card_powersetCard, div_eq_mul_inv]

end DeepThought.SquareParityXor
end
