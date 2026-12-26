import Mathlib
namespace DeepThought.ArrowTwin

abbrev State := Bool × List Bool

def step : State → State
  | (p, []) => (p, [])
  | (p, x :: xs) => (!x, xs ++ [x ^^ p])

def undo (s : State) : State :=
  match s.2.reverse with
  | [] => s
  | y :: ys =>
    let x := !s.1
    (x ^^ y, x :: ys.reverse)

theorem invert (s : State) : undo (step s) = s := by
  rcases s with ⟨p, _ | ⟨x, xs⟩⟩
  · rfl
  · cases p <;> cases x <;> simp [step, undo]

theorem fixedSize (s : State) : (step s).2.length = s.2.length := by
  rcases s with ⟨p, _ | ⟨x, xs⟩⟩ <;> simp [step]

def readBits : ℕ → State → List Bool
  | 0, _ => []
  | n+1, s => s.2.headD false :: readBits n (step s)

theorem readPrefix (xs ys : List Bool) (p : Bool) :
    readBits xs.length (p, xs ++ ys) = xs := by
  induction xs generalizing ys p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.cons_append, readBits, step, List.append_assoc]
    rw [ih]
    rfl

theorem reveal (x p : Bool) (xs : List Bool) :
    readBits (xs.length + 2) (p, x :: xs) = x :: (xs ++ [x ^^ p]) := by
  have h := readPrefix (xs ++ [x ^^ p]) [] (!x)
  simp only [List.append_nil, List.length_append, List.length_singleton] at h
  exact congrArg (List.cons x) h

def parity : List Bool → Bool
  | [] => false
  | x :: xs => (!x) ^^ parity xs

theorem lastParity (xs : List Bool) (b : Bool) :
    parity (xs ++ [b]) = (parity xs ^^ (!b)) := by
  induction xs with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append, parity, ih, Bool.xor_assoc]

def clock (s : State) := s.1 ^^ parity s.2

theorem phase (x p : Bool) (xs : List Bool) :
    clock (step (p, x :: xs)) = (clock (p, x :: xs) ^^ (!x)) := by
  simp only [clock, step, lastParity, parity]
  cases parity xs <;> cases x <;> cases p <;> rfl

theorem decode (x p : Bool) (xs : List Bool) :
    ((x ^^ (x ^^ p)) ^^ parity (x :: xs)) = clock (p, x :: xs) := by
  cases x <;> cases p <;> rfl
end DeepThought.ArrowTwin
