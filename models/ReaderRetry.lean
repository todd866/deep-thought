import ReaderTree
import Mathlib.Data.List.FinRange

/-! At each site the three successive replies are a, b, a XOR b.
One false report breaks exactly one triple. Then the next two reads
of that site must be reliable. A clean survey needs no retry. -/
namespace DeepThought.ReaderRetry
open Function Finset ReaderTree
variable {n : ℕ}
abbrev Triple := Bool × Bool × Bool

def first (i : Fin n) : Query n :=
  ⟨i,Prod.fst,by decide⟩

def second (i : Fin n) : Query n :=
  ⟨i,Prod.snd,by decide⟩

def parity (i : Fin n) : Query n :=
  ⟨i,fun a => a.1 ^^ a.2,by decide⟩

def errors (r : Triple) (a : Letter) :=
  miss r.1 a.1 + miss r.2.1 a.2 + miss r.2.2 (a.1 ^^ a.2)

def suspect (r : Triple) := r.2.2 ≠ (r.1 ^^ r.2.1)

def guess (r : Triple) : Letter := (r.1,r.2.1)

theorem sound : ∀ r a, errors r a = 0 → ¬ suspect r ∧ a = guess r := by
  unfold suspect
  decide

theorem detect : ∀ r a, errors r a ≤ 1 → ¬ suspect r → a = guess r := by
  unfold suspect
  decide

abbrev Log (n : ℕ) := Fin n → Triple

def tally (r : Log n) (y : Config n) := ∑ j, errors (r j) (y j)

theorem one (r : Log n) (y : Config n) (i : Fin n) : errors (r i) (y i) ≤ tally r y :=
  single_le_sum (f := fun j => errors (r j) (y j)) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem two (r : Log n) (y : Config n) {i j : Fin n} (ne : i ≠ j) :
    errors (r i) (y i) + errors (r j) (y j) ≤ tally r y := by
  have h := sum_le_univ_sum_of_nonneg (s := {i,j})
    (f := fun k => errors (r k) (y k)) (fun _ => Nat.zero_le _)
  simpa [ne,tally] using h

/-- A phase-aligned retry consumes two more bits. In the clean branch
we pad the decision tree to fixed depth and ignore both replies. -/
def finish (base : Fin n) (r : Log n) : Tree n 2 :=
  let est : Config n := fun j => guess (r j)
  match (List.finRange n).find? (fun i => decide ((r i).2.2 ≠ ((r i).1 ^^ (r i).2.1))) with
  | some i => .branch (first i) fun a => .branch (second i) fun b =>
      .leaf (update est i (a,b))
  | none => .branch (first base) fun _ => .branch (second base) fun _ => .leaf est

theorem checked (base : Fin n) (r : Log n) : Solves (finish base r) (tally r) := by
  unfold finish
  dsimp only
  split
  · rename_i i found
    have caught := List.find?_some found
    have bad : suspect (r i) := by simpa [suspect] using caught
    intro a b y budget
    change tally r y + miss a (y i).1 + miss b (y i).2 ≤ 1 at budget
    have nonzero : errors (r i) (y i) ≠ 0 := fun e => (sound _ _ e).1 bad
    have h := one r y i
    funext j
    by_cases e : j = i
    · subst j
      rw [update_self]
      have hit : ∀ c d, miss c d = 0 → c = d := by decide
      exact Prod.ext (hit _ _ (by omega) : a = (y i).1).symm
        (hit _ _ (by omega) : b = (y i).2).symm
    · rw [update_of_ne e]
      have both := two r y e
      exact (sound _ _ (by omega : errors (r j) (y j) = 0)).2
  · rename_i clean
    intro a b y budget
    change tally r y + miss a (y base).1 + miss b (y base).2 ≤ 1 at budget
    funext j
    have ok : ¬ suspect (r j) := by
      have e := List.find?_eq_none.mp clean j (List.mem_finRange j)
      simpa [suspect] using e
    exact detect _ _ ((one r y j).trans (by omega)) ok

def survey (base : Fin n) (r : Log n) (todo : List (Fin n)) :
    Tree n (3*todo.length + 2) :=
  match todo with
  | [] => finish base r
  | i :: tail => .branch (first i) fun a => .branch (second i) fun b =>
      .branch (parity i) fun c => survey base (update r i (a,b,c)) tail

def prior (r : Log n) (todo : List (Fin n)) (y : Config n) :=
  ∑ j, if j ∈ todo then 0 else errors (r j) (y j)

theorem add (r : Log n) (i : Fin n) (tail : List (Fin n)) (fresh : i ∉ tail)
    (a b c : Bool) (y : Config n) :
    prior r (i :: tail) y + miss a (y i).1 + miss b (y i).2 + miss c ((y i).1 ^^ (y i).2) =
      prior (update r i (a,b,c)) tail y := by
  have E (j : Fin n) :
      (if j ∈ tail then 0 else errors (update r i (a,b,c) j) (y j)) =
      (if j ∈ i :: tail then 0 else errors (r j) (y j)) +
      (if j = i then errors (a,b,c) (y i) else 0) := by
    by_cases h : j = i
    · subst j; simp [fresh]
    · simp [h]
  unfold prior
  simp_rw [E]
  rw [sum_add_distrib,sum_ite_eq']
  simp [errors,add_assoc]

theorem run (base : Fin n) (r : Log n) (todo : List (Fin n)) (unique : todo.Nodup) :
    Solves (survey base r todo) (prior r todo) := by
  induction todo generalizing r with
  | nil =>
    have e : prior r [] = tally r := by funext y; simp [prior,tally]
    rw [e]
    exact checked base r
  | cons i tail ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    intro a b c
    have solved := ih (update r i (a,b,c)) rest
    rw [show prior (update r i (a,b,c)) tail =
      fun y => prior r (i::tail) y + miss a (y i).1 + miss b (y i).2 +
        miss c ((y i).1 ^^ (y i).2) from (funext (add r i tail fresh a b c)).symm] at solved
    exact solved

theorem optimal (base : Fin n) :
    ∃ tree : Tree n (3*n+2), Solves tree (fun _ => 0) := by
  let blank : Log n := fun _ => (false,false,false)
  have h := run base blank (List.finRange n) (List.nodup_finRange n)
  have z : prior blank (List.finRange n) = fun _ => 0 := by
    funext y
    simp [prior]
  rw [z] at h
  have e : ∃ tree : Tree n (3*(List.finRange n).length+2), Solves tree (fun _ => 0) :=
    ⟨_,h⟩
  rw [List.length_finRange] at e
  exact e

end DeepThought.ReaderRetry
