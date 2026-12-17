import Std

namespace DeepThought.ParityProof

/-- A signed parity row `(mask, sign)` is satisfied by `f` when `f mask = sign`. -/
def Sat (rows : List (Nat × Bool)) (f : Nat → Bool) : Prop :=
  ∀ row ∈ rows, f row.1 = row.2

/-- Xor of a row list, componentwise on mask and sign; the empty list gives `(0, false)`. -/
def combine : List (Nat × Bool) → Nat × Bool
  | [] => (0, false)
  | row :: rest => (row.1 ^^^ (combine rest).1, row.2 ^^ (combine rest).2)

/-- Induction step: a linear `f` with `f 0 = false` agrees on the mask and sign of satisfied rows. -/
theorem combine_linear (f : Nat → Bool) (zero : f 0 = false)
    (linear : ∀ x y, f (x ^^^ y) = (f x ^^ f y)) (rows : List (Nat × Bool))
    (sat : Sat rows f) :
    f (combine rows).1 = (combine rows).2 := by
  induction rows with
  | nil => simp [combine, zero]
  | cons row rest ih =>
    have hr := sat row (by simp)
    have ht : Sat rest f := fun r h => sat r (List.mem_cons_of_mem _ h)
    simp only [combine, linear, hr, ih ht]

/-- A witness whose combine is `(0, true)` refutes every linear assignment with `f 0 = false`. -/
theorem refute (rows witness : List (Nat × Bool)) (included : ∀ r ∈ witness, r ∈ rows)
    (bad : combine witness = (0, true)) (f : Nat → Bool) (zero : f 0 = false)
    (linear : ∀ x y, f (x ^^^ y) = (f x ^^ f y)) : ¬ Sat rows f := by
  intro sat
  have h := combine_linear f zero linear witness (fun r h => sat r (included r h))
  rw [bad] at h
  have key : f 0 = true := h
  rw [zero] at key
  exact Bool.noConfusion key

/-- Four-way xor swap. -/
theorem xor_pair_swap (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- `&&` distributes over `^^` on the left. -/
theorem and_xor_left (a b v : Bool) : ((a ^^ b) && v) = ((a && v) ^^ (b && v)) := by
  cases a <;> cases b <;> cases v <;> rfl

/-- A concrete finite parity assignment: the values `vals` on the bit positions `pos`. -/
def parity (vals : Nat → Bool) : List Nat → Nat → Bool
  | [], _ => false
  | i :: rest, n => (n.testBit i && vals i) ^^ parity vals rest n

theorem parity_zero (vals : Nat → Bool) (pos : List Nat) : parity vals pos 0 = false := by
  induction pos with
  | nil => rfl
  | cons i rest ih => simp [parity, Nat.zero_testBit, ih]

theorem parity_xor (vals : Nat → Bool) (pos : List Nat) (x y : Nat) :
    parity vals pos (x ^^^ y) = (parity vals pos x ^^ parity vals pos y) := by
  induction pos with
  | nil => rfl
  | cons i rest ih =>
      simp only [parity, Nat.testBit_xor, and_xor_left, ih]
      rw [xor_pair_swap]

/-- The unweighted case: the xor of the test bits at a list of set bit positions. -/
theorem parity_setBits (pos : List Nat) (n : Nat) :
    parity (fun _ => true) pos n = List.foldr (fun i acc => (n.testBit i ^^ acc)) false pos := by
  induction pos with
  | nil => rfl
  | cons i rest ih => simp [parity, ih]

/-- Every concrete finite parity assignment is covered by `refute`. -/
theorem parity_covered (vals : Nat → Bool) (pos : List Nat)
    (rows witness : List (Nat × Bool)) (included : ∀ r ∈ witness, r ∈ rows)
    (bad : combine witness = (0, true)) :
    ¬ Sat rows (parity vals pos) :=
  refute rows witness included bad (parity vals pos) (parity_zero vals pos) (parity_xor vals pos)

end DeepThought.ParityProof
