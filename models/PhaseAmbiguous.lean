import Mathlib.Tactic.Abel

/-! Common records for a sum rule and one altered coefficient.
Coordinates and pulses are in an arbitrary additive commutative group. -/
namespace DeepThought.PhaseAmbiguous
variable {X : Type*} [AddCommGroup X]

def both (a b c d p y : X) : Prop :=
  y = a+b+c+d+p ∧ y = a+b-(c+c)+d+p

theorem six (a b p q : X) :
    let u := a+b+p
    let v := b+u+q
    both a b 0 0 p u ∧ both b 0 0 u q v := by
  simp [both]

theorem eight (p q r s : X) :
    let a := q-p
    let b := -q
    both a b 0 0 p 0 ∧ both b 0 0 0 q 0 ∧
    both 0 0 0 0 r r ∧ both 0 0 0 r s (r+s) := by
  simp only [both]
  repeat' first | constructor | abel

end DeepThought.PhaseAmbiguous
