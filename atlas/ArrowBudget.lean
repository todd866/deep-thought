import Mathlib
namespace DeepThought.ArrowBudget

variable {α β : Type*} [DecidableEq β]

-- A partial decoder applied to P phases can report at most P different answers.
theorem reports (s : Finset α) (f : α → β) (P : ℕ) (h : s.card ≤ P) :
    (s.image f).card ≤ P := Finset.card_image_le.trans h

-- Uniform packets outside a candidate's report set give a distinguishing event.
theorem missed (short seen : Finset β) (P : ℕ) (h : seen.card ≤ P) :
    short.card ≤ (short \ seen).card + P := by
  have sub : short ⊆ (short \ seen) ∪ seen := by
    intro x hx
    by_cases he : x ∈ seen <;> simp [he, hx]
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left h _))

theorem lower (short seen : Finset β) (P r : ℕ) (h : seen.card ≤ P) :
    (short.card : ℚ) / 2^r - P / (2^r : ℚ) ≤
    ((short \ seen).card : ℚ) / 2^r := by
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_le_iff_le_add.mpr
  exact_mod_cast missed short seen P h

-- On a common finite sample space disagreement can change event counts
-- by at most the size of the exceptional set.
theorem coupling (A B bad : Finset β) (h : ∀ x ∈ A, x ∉ bad → x ∈ B) :
    A.card ≤ B.card + bad.card := by
  have sub : A ⊆ B ∪ bad := by
    intro x hx
    by_cases hb : x ∈ bad
    · exact Finset.mem_union_right _ hb
    · exact Finset.mem_union_left _ (h x hx hb)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem slack (k g : ℕ) :
    (23 * 2^k : ℚ) / 2^(k+1+g) = 23 / (2 * 2^g : ℚ) := by
  rw [pow_add, pow_succ]
  field_simp

theorem markerEnd (remaining : ℕ) (h : remaining ≤ 12) :
    (if remaining ≥ 10 then remaining else remaining + 12) ≤ 21 := by
  split <;> omega
end DeepThought.ArrowBudget
