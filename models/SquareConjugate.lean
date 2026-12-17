import Std

namespace DeepThought.SquareConjugate

variable {ι : Type}

def relative (base : ι) (s : ι → Bool) (j : ι) : Bool := s base ^^ s j

theorem quotient (base : ι) (s t : ι → Bool) :
    relative base s = relative base t ↔ t = s ∨ t = fun i => !(s i) := by
  constructor
  · intro h
    by_cases e : s base = t base
    · left
      funext i
      have a := congrFun h i
      unfold relative at a
      revert a
      rw [e]
      cases t base <;> cases t i <;> cases s i <;> decide
    · right
      funext i
      have a := congrFun h i
      unfold relative at a
      revert a e
      cases s base <;> cases t base <;> cases t i <;> cases s i <;> decide
  · rintro (rfl | rfl)
    · rfl
    · funext i
      change (s base ^^ s i) = ((!s base) ^^ (!s i))
      cases s base <;> cases s i <;> decide

theorem localProducts (base : ι) (s a b : ι → Bool)
    (h : ∀ i, (a i ^^ b i) = s i) (i : ι) :
    (relative base a i ^^ relative base b i) = relative base s i := by
  unfold relative
  rw [← h base, ← h i]
  cases a base <;> cases a i <;> cases b base <;> cases b i <;> decide

theorem realCorrection (k : Nat) :
    (k + 2 * (k / 2 % 2)) % 4 = k % 2 := by omega

theorem sameSector (k l : Nat) (h : k % 2 = l % 2) :
    (k + 2 * (k / 2 % 2)) % 4 = (l + 2 * (l / 2 % 2)) % 4 := by
  rw [realCorrection, realCorrection, h]

end DeepThought.SquareConjugate
