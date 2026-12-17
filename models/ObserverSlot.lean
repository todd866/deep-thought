import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

namespace DeepThought.ObserverSlot

-- Canonical representatives for invertible strides up to reversal.
def classes (n : ℕ) := ((Finset.range n).filter
  (fun d => 0 < d ∧ 2*d < n ∧ Nat.gcd d n = 1)).card

theorem shortlist : ∀ n : Fin 37, 14 ≤ classes n.val → n.val = 29 ∨ n.val = 31 := by
  decide +kernel

def slot (i : Fin 37) : Fin 37 := ⟨i.val^7 % 37, Nat.mod_lt _ (by decide)⟩
def undo (i : Fin 37) : Fin 37 := ⟨i.val^31 % 37, Nat.mod_lt _ (by decide)⟩

theorem invertible : ∀ i, undo (slot i) = i ∧ slot (undo i) = i := by decide +kernel

theorem distance (x y : Fin 37 → Bool) :
    ∀ i, (x (undo (slot i)) ≠ y (undo (slot i))) ↔ x i ≠ y i := by
  intro i
  rw [(invertible i).1]

end DeepThought.ObserverSlot
