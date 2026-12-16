import SquareClock
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A missing record can always absorb the offset. -/
namespace DeepThought.SquareSeam
open Finset
abbrev Digit := ZMod 4
variable {I : Type*} [Fintype I] [DecidableEq I]

def check (p : I → Equiv.Perm Digit) (w : I → Digit) : Digit :=
  ∑ i, p i (w i)

theorem update (p : I → Equiv.Perm Digit) (w : I → Digit) (j : I) (x : Digit) :
    check p (Function.update w j x) =
    (∑ i ∈ univ.erase j, p i (w i)) + p j x := by
  unfold check
  rw [← sum_erase_add _ _ (mem_univ j), Function.update_self]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Function.update_of_ne (mem_erase.mp hi).1]

theorem missing (p : I → Equiv.Perm Digit) (w : I → Digit) (j : I) (d : Digit) :
    ∃! x, check p (Function.update w j x) = d := by
  let s := ∑ i ∈ univ.erase j, p i (w i)
  refine ⟨(p j).symm (d-s), ?_, ?_⟩
  · change check p (Function.update w j ((p j).symm (d-s))) = d
    rw [update, Equiv.apply_symm_apply]
    change s+(d-s) = d
    rw [add_comm,sub_add_cancel]
  · intro y h
    rw [update] at h
    apply (p j).injective
    rw [Equiv.apply_symm_apply,eq_sub_iff_add_eq,add_comm]
    exact h

omit [DecidableEq I] in
theorem separate (p : I → Equiv.Perm Digit) (w : I → Digit) (a b : Digit)
    (diff : a ≠ b) (h : check p w = a) : check p w ≠ b := by
  rw [h]
  exact diff

theorem backwards : ∀ (a m d : Digit),
    (a = (a+m+d)+m+d ↔ m+d = 0 ∨ m+d = 2) := by decide

theorem symmetric : ∀ (a m d : Digit), a = d - ((d-(a+m))+m) := by decide

end DeepThought.SquareSeam
