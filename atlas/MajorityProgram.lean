import Mathlib
namespace DeepThought.MajorityProgram

/-- Same Boolean expression as nine-fourths OscillatorLogic.maj at a82a4cff. -/
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
abbrev Input := Bool × Bool
abbrev Bank := Input → Bool

def step (state : Bool) (pins : Input) := maj pins.1 pins.2 state
def hold := (false,true)

theorem retained (s : Bool) (n : ℕ) :
    (List.replicate n hold).foldl step s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,show step s hold = s by cases s <;> rfl,ih]

def load (s p : Bank) : Bank := fun i => step (s i) (p i,p i)
def waitFor (s : Bank) (n : ℕ) : Bank :=
  fun i => (List.replicate n hold).foldl step (s i)

def mux (sel low high : Bool) :=
  maj (maj (!sel) low false) (maj sel high false) true

def read (s : Bank) (i : Input) :=
  mux i.1 (mux i.2 (s (false,false)) (s (false,true)))
          (mux i.2 (s (true,false)) (s (true,true)))

theorem select (a b c : Bool) : mux a b c = if a then c else b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem lookup (s : Bank) (i : Input) : read s i = s i := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [read,select]

theorem programmed (s p : Bank) (n : ℕ) :
    read (waitFor (load s p) n) = p := by
  funext i
  rw [lookup]
  unfold waitFor
  rw [retained]
  unfold load
  cases p i <;> rfl

theorem minimum {S : Type} [Fintype S] (write : Bank → S) (decode : S → Bank)
    (ok : ∀ p, decode (write p) = p) : 16 ≤ Fintype.card S := by
  have h := Fintype.card_le_of_injective write (Function.LeftInverse.injective ok)
  simpa [Bank,Input,Fintype.card_fun] using h

end DeepThought.MajorityProgram
