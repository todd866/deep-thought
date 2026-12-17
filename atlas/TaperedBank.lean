import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace DeepThought.TaperedBank

/-- Active modes ordered from the smallest to the largest square. -/
abbrev Grid (n : ℕ) := (i : Fin n) → Fin (2^(i.val+1)) × Fin (2^(i.val+1))

theorem count (n : ℕ) : Fintype.card (Grid n) = 2^(n*(n+1)) := by
  unfold Grid
  rw [Fintype.card_pi]
  simp only [Fintype.card_prod, Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, ← pow_add, ← pow_add]
    congr 1
    ring

/-- If a shared drive cannot serve two grid points, this many bits are necessary. -/
theorem budget (n bits : ℕ) (select : Grid n → (Fin bits → Bool))
    (sep : Function.Injective select) : n*(n+1) ≤ bits := by
  have h := Fintype.card_le_of_injective select sep
  rw [count, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

end DeepThought.TaperedBank
