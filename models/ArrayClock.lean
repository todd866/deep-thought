import ArraySector
import Mathlib.Tactic.FinCases

/-! Sampling both cells every other tick conjugates the two-cell XOR
array to the array with squared wiring. The recoding preserves the
second cell at every site, so this comparison uses the same sensor. -/
namespace DeepThought.ArrayClock
open Function ArrayTrace ArrayWindow ArraySector
variable {n : ℕ}

abbrev State (n : ℕ) := Board Bool n 1

def word (a b : Bool) (c : Fin 2) : Bool := if c = 0 then a else b

theorem same {x y : State n} (a : ∀ j, x j 0 = y j 0)
    (b : ∀ j, x j 1 = y j 1) : x = y := by
  funext j c
  change Fin 2 at c
  fin_cases c
  · exact a j
  · exact b j

def step (d : Equiv.Perm (Fin n)) (x : State n) (j : Fin n) : Fin 2 → Bool :=
  word (x j 1) (x (d.symm j) 0 ^^ x (d.symm j) 1)

def recover (d : Equiv.Perm (Fin n)) (x : State n) (j : Fin n) : Fin 2 → Bool :=
  word (x (d j) 1 ^^ x j 0) (x j 0)

def round (d : Equiv.Perm (Fin n)) : Equiv.Perm (State n) where
  toFun := step d
  invFun := recover d
  left_inv x := by
    apply same <;> intro j <;> simp [step,recover,word]
  right_inv x := by
    apply same <;> intro j <;> simp [step,recover,word]

theorem law (d : Equiv.Perm (Fin n)) : Law d (round d) where
  shift x j c := by
    have e : c = 0 := Subsingleton.elim _ _
    subst c
    rfl
  local_read x y j eq := by
    change (x (d.symm (d j)) 0 ^^ x (d.symm (d j)) 1) =
      (y (d.symm (d j)) 0 ^^ y (d.symm (d j)) 1)
    rw [d.symm_apply_apply, eq]

def recode (d : Equiv.Perm (Fin n)) (x : State n) (j : Fin n) : Fin 2 → Bool :=
  word (x j 0 ^^ x (d j) 1) (x j 1)

theorem undo (d : Equiv.Perm (Fin n)) (x : State n) : recode d (recode d x) = x := by
  apply same <;> intro j <;> simp [recode,word]

def shear (d : Equiv.Perm (Fin n)) : Equiv.Perm (State n) :=
  ⟨recode d, recode d, undo d, undo d⟩

theorem double (d : Equiv.Perm (Fin n)) (x : State n) :
    shear d (round d (round d x)) = round (d*d) (shear d x) := by
  apply same <;> intro j
  · simp [shear, round, recode, step, word]
    generalize x (d.symm j) 0 = a
    generalize x (d.symm j) 1 = b
    generalize x j 1 = c
    cases a <;> cases b <;> cases c <;> rfl
  · have twice : (d*d).symm j = d.symm (d.symm j) := rfl
    simp [shear, round, recode, step, word, twice]
    generalize x (d.symm j) 1 = a
    generalize x (d.symm (d.symm j)) 0 = b
    generalize x (d.symm (d.symm j)) 1 = c
    cases a <;> cases b <;> cases c <;> rfl

theorem sampled (d : Equiv.Perm (Fin n)) (x : State n) (t : ℕ) :
    shear d ((round d)^[2*t] x) = (round (d*d))^[t] (shear d x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,iterate_succ_apply',iterate_succ_apply',double,ih,iterate_succ_apply']

def evenScan (d : Equiv.Perm (Fin n)) (i : Fin n) (t : ℕ) (x : State n) (k : Fin t) :=
  (round d)^[2*(k.val+1)] x i 1

theorem reading (d : Equiv.Perm (Fin n)) (i : Fin n) (t : ℕ) (x : State n) :
    evenScan d i t x = scan (round (d*d)) i t (shear d x) := by
  funext k
  have e := congrArg (fun z : State n => z i 1) (sampled d x (k.val+1))
  exact e

theorem visible (d : Equiv.Perm (Fin n)) (i : Fin n) (t : ℕ)
    (enough : 2 * minimalPeriod (d*d) i ≤ t) (x y : State n) :
    evenScan d i t x = evenScan d i t y ↔
      Agree ((d*d).SameCycle i) (shear d x) (shear d y) := by
  rw [reading,reading]
  exact observation (law _) i _ _ t enough

end DeepThought.ArrayClock
