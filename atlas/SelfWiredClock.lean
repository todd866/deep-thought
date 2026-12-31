import Mathlib

namespace DeepThought.SelfWiredClock

-- The old wiring selects how the fresh inputs are prepared. The subsequent
-- comparison may change both wiring and data. Undo that comparison first.
def prepare {A B : Type} (prep : A → Equiv.Perm B) : Equiv.Perm (A × B) where
  toFun z := (z.1, prep z.1 z.2)
  invFun z := (z.1, (prep z.1).symm z.2)
  left_inv z := by simp
  right_inv z := by simp

def update {A B : Type} (prep : A → Equiv.Perm B) (compare : Equiv.Perm (A × B)) :=
  (prepare prep).trans compare

theorem recover {A B : Type} (prep : A → Equiv.Perm B) (compare : Equiv.Perm (A × B))
    (z : A × B) :
    let out := update prep compare z
    let old := compare.symm out
    old.1 = z.1 ∧ (prep old.1).symm old.2 = z.2 := by
  simp [update,prepare]

abbrev Input := Fin 4 → Bool
abbrev Rule := Input → Bool

def parity (s : Bool) (x : Input) : Bool := x 0 ^^ x 1 ^^ x 2 ^^ x 3 ^^ s
def tap (i : Fin 4) (s : Bool) (x : Input) := x i ^^ s
def constantInput (v : Bool) : Input := fun _ => v

def extreme (f : Rule) (v : Bool) : Prop :=
  ∃ x : Input, (∀ i, x i = v) ∧ f x = v

theorem endpoint (f : Rule) (v : Bool) : extreme f v ↔ f (constantInput v) = v := by
  constructor
  · rintro ⟨x,h,k⟩
    have : x = constantInput v := funext h
    exact this ▸ k
  · intro h
    exact ⟨constantInput v,fun _ => rfl,h⟩

-- The parity exit requires five zeroes. A single-input exit needs five ones.
theorem parityExit (s : Bool) : extreme (parity s) false ↔ s = false := by
  rw [endpoint]
  cases s <;> decide

theorem tapExit (i : Fin 4) (s : Bool) : extreme (tap i s) true ↔ s = false := by
  rw [endpoint]
  cases s <;> simp [tap,constantInput]

theorem oppositeTap (i : Fin 4) (x : Input) : tap i true x ≠ x i := by
  unfold tap
  cases x i <;> decide

-- Fixed initial row. Each alternative has positive probability even after
-- subtracting the bound on exceptional batches and truncated random tapes.
def err : ℚ := 1/2^90 + 32000000/2^128

theorem twoBasins :
    (23599457:ℚ)/10^9 - 500*err > 235/10000 ∧
    (34009938:ℚ)/10^9 - 500*err > 34/1000 := by decide +kernel

theorem formation : (55865038:ℚ)/10^9 > 11/200 := by decide +kernel

theorem longWindow :
    let H : ℚ := 10^9
    (189/200)^512 + (256000+H)*err + H/2^96 + 16*H*(113/120)^1024 <
      3/10^13 := by decide +kernel

theorem severed :
    (1/32:ℚ)*(24/120) = 1/160 ∧ (1/32:ℚ)*(32/120) = 1/120 ∧
    (159/160:ℚ)^4096 + 4096*err < 1/10^11 := by decide +kernel

end DeepThought.SelfWiredClock
