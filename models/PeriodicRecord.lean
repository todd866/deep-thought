import Mathlib.GroupTheory.OrderOfElement

/-! Physical clocks and cyclic observations. Exact observations on one
period distinguish the labels. No run time for obtaining a label is claimed. -/
namespace DeepThought.PeriodicRecord
open Function Set
variable {G : Type*} [AddGroup G]

def tick (p : G) (n : ℕ) := n • p

theorem aliases (p : G) (n m : ℕ) :
    tick p n = tick p m ↔ n % addOrderOf p = m % addOrderOf p :=
  nsmul_eq_nsmul_iff_modEq

theorem one_turn (p : G) : Injective (fun n : Fin (addOrderOf p) => tick p n.val) := by
  intro n m h
  have e := (aliases p _ _).mp h
  rw [Nat.mod_eq_of_lt n.isLt,Nat.mod_eq_of_lt m.isLt] at e
  exact Fin.ext e

/-- Equality of records survives every change of coordinates with a left inverse. -/
theorem recode {Y : Type*} (p : G) (write : G → Y) (read : Y → G)
    (undo : LeftInverse read write) (n m : ℕ) :
    write (tick p n) = write (tick p m) ↔ n % addOrderOf p = m % addOrderOf p :=
  undo.injective.eq_iff.trans (aliases p n m)

/-- An unwrapped count is a different target. Even complete future states
agree when the starts differ by a period. -/
theorem forgotten_turn (p : G) (pos : 0 < addOrderOf p) (n : ℕ) :
    ∃ m > n, ∀ k : ℕ, tick p (m+k) = tick p (n+k) := by
  refine ⟨n + addOrderOf p, Nat.lt_add_of_pos_right pos,fun k => ?_⟩
  rw [aliases,Nat.add_right_comm,Nat.add_mod_right]

theorem cannot_count (p : G) (pos : 0 < addOrderOf p) (read : (ℕ → G) → ℕ) :
    ∃ n : ℕ, read (fun k => tick p (n+k)) ≠ n := by
  obtain ⟨m,h,e⟩ := forgotten_turn p pos 0
  by_contra! all
  have eq := congrArg read (funext e)
  rw [all,all] at eq
  exact h.ne eq.symm

end DeepThought.PeriodicRecord
