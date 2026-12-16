import Calibration

/-! Suspension of a parity measurement. Each old top cell acquires two cones.
Both see the old cell as a shared face. The other faces of each cone carry
one copy of the old variables. The lifted query reads both copies by XOR.

This models incidence equations over F₂. Identifying the equations produced
from any given simplex list is a separate combinatorial check. -/
namespace DeepThought.Suspension
open Worlds Calibration

structure System where
  X : Type
  I : Type
  read : X → I → Bool
  rhs : I → Bool
  query : X → Bool
  zero : X
  add : X → X → X
  read_zero : ∀ i, read zero i = false
  query_zero : query zero = false
  read_add : ∀ x y i, read (add x y) i = (read x i ^^ read y i)
  query_add : ∀ x y, query (add x y) = (query x ^^ query y)

def System.possible (s : System) (b : Bool) : Prop :=
  ∃ x, (∀ i, s.read x i = s.rhs i) ∧ s.query x = b

/-- Either cone may carry the original right hand side. The other gets zero. -/
def System.cones (s : System) (pole : Bool) : System where
  X := (Bool → s.X) × (s.I → Bool)
  I := Bool × s.I
  read x i := s.read (x.1 i.1) i.2 ^^ x.2 i.2
  rhs i := if i.1 = pole then s.rhs i.2 else false
  query x := s.query (x.1 false) ^^ s.query (x.1 true)
  zero := (fun _ => s.zero, fun _ => false)
  add x y := (fun p => s.add (x.1 p) (y.1 p), fun i => x.2 i ^^ y.2 i)
  read_zero i := by simp [s.read_zero]
  query_zero := by simp
  read_add x y i := by
    simp only [s.read_add]
    simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
  query_add x y := by
    simp only [s.query_add]
    simp only [Bool.xor_assoc, Bool.xor_left_comm]

/-- Every base witness lifts by setting one copy and all shared faces to zero.
Conversely adding the two cone equations cancels the shared face. -/
theorem possible_cones (s : System) (pole b : Bool) :
    (s.cones pole).possible b ↔ s.possible b := by
  constructor
  · rintro ⟨⟨x, side⟩, laws, answer⟩
    refine ⟨s.add (x false) (x true), ?_, (s.query_add _ _).trans answer⟩
    intro i
    rw [s.read_add]
    have f := laws (false, i)
    have t := laws (true, i)
    simp only [System.cones] at f t
    calc
      _ = ((s.read (x false) i ^^ side i) ^^ (s.read (x true) i ^^ side i)) := by
          simp [Bool.xor_left_comm, Bool.xor_comm]
      _ = _ := by rw [f, t]; cases pole <;> simp
  · rintro ⟨x, laws, answer⟩
    refine ⟨(fun p => if p = pole then x else s.zero, fun _ => false), ?_, ?_⟩
    · rintro ⟨p, i⟩
      by_cases h : p = pole <;> simp [System.cones, h, laws, s.read_zero]
    · cases pole <;> simp [System.cones, s.query_zero, answer]

def System.iterate (s : System) : List Bool → System
  | [] => s
  | p :: rest => (s.cones p).iterate rest

theorem possible_iterate (s : System) (poles : List Bool) (b : Bool) :
    (s.iterate poles).possible b ↔ s.possible b := by
  induction poles generalizing s with
  | nil => rfl
  | cons p ps ih => rw [System.iterate, ih, possible_cones]

theorem zero_parity (l : List Nat) : parity (fun _ => false) l = false := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [parity, ih]

def incidence (laws : List Law) (q : List Nat) : System where
  X := State
  I := Fin laws.length
  read x i := parity x (laws.get i).1
  rhs i := (laws.get i).2
  query x := parity x q
  zero _ := false
  add x y i := x i ^^ y i
  read_zero _ := zero_parity _
  query_zero := zero_parity _
  read_add x y _ := parity_add x y _
  query_add x y := parity_add x y _

/-- Exact preservation of both possible answers, including the case where
neither answer is possible. There is no bound on the number of suspensions. -/
theorem measured_world (laws : List Law) (q : List Nat) (poles : List Bool) (b : Bool) :
    ((incidence laws q).iterate poles).possible b ↔
      Nonempty (World (laws ++ [(q, b)])) := by
  rw [possible_iterate]
  constructor
  · rintro ⟨x, h, hb⟩
    refine ⟨⟨x, List.all_eq_true.mpr ?_⟩⟩
    intro r hr
    apply beq_iff_eq.mpr
    rcases List.mem_append.mp hr with hleft | hright
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hleft
      exact h i
    · obtain rfl := List.mem_singleton.mp hright
      exact hb
  · rintro ⟨w⟩
    have h := List.all_eq_true.mp w.agrees
    exact ⟨w.state, fun i => beq_iff_eq.mp
        (h (laws.get i) (List.mem_append_left _ (List.get_mem _ _))),
      beq_iff_eq.mp (h (q, b) (List.mem_append_right _ (by simp)))⟩

end DeepThought.Suspension
