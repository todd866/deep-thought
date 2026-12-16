import Mathlib.Tactic.Abel

/-! Collision constraints for the eight-tick protocol, in tripled phases.
a,b,c are the first three readings, p and q the fifth and sixth pulses. -/
namespace DeepThought.PhaseDelay
variable {X : Type*} [AddCommGroup X]

def collision (a b c p q : X) : Prop :=
  a + b - (c+c) + p = 0 ∧ b - c + q = 0

theorem forced (a b c p q : X) (h : collision a b c p q) :
    a - b + p = q + q := by
  calc
    a - b + p = (a+b-(c+c)+p) - ((b-c+q)+(b-c+q)) + (q+q) := by abel
    _ = q+q := by rw [h.1,h.2]; simp

theorem witness (a b p q : X) (h : a - b + p = q + q) :
    collision a b (b+q) p q := by
  constructor
  · calc
      a+b-((b+q)+(b+q))+p = a-b+p-(q+q) := by abel
      _ = 0 := sub_eq_zero.mpr h
  · abel

theorem late (a p q : X) :
    ∃ b c, collision a b c p q := by
  refine ⟨a+p-(q+q), _, witness _ _ _ _ ?_⟩
  abel

theorem binary (a p : X) :
    ∃ b, ∀ q : X, q+q = 0 → ∃ c, collision a b c p q := by
  refine ⟨a+p, ?_⟩
  intro q h
  refine ⟨_, witness _ _ _ _ ?_⟩
  rw [h]
  abel

end DeepThought.PhaseDelay
