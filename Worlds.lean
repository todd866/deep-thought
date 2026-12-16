/- Finite incidence systems. An equation is one cell's local boundary law.
   The kernel checks witnesses and obstructions without trusting the solver. -/
namespace Worlds

abbrev State := Nat → Bool
abbrev Law := List Nat × Bool

def parity (x : State) : List Nat → Bool
  | [] => false
  | i :: is => x i ^^ parity x is

def holds (x : State) (r : Law) := parity x r.1 == r.2

structure World (laws : List Law) where
  state : State
  agrees : laws.all (holds state) = true

def toggle (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if i = j then js else j :: toggle i js

theorem parity_toggle (x : State) (i : Nat) (l : List Nat) :
    parity x (toggle i l) = (x i ^^ parity x l) := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    by_cases h : i = j
    · subst j
      simp [toggle, parity]
    · simp only [toggle, ite_eq_right h, parity, ih]
      rw [← Bool.xor_assoc, Bool.xor_comm (x j), Bool.xor_assoc]

def merge (a b : Law) : Law := (a.1.foldr toggle b.1, a.2 ^^ b.2)

theorem parity_merge (x : State) (a b : List Nat) :
    parity x (a.foldr toggle b) = (parity x a ^^ parity x b) := by
  induction a with
  | nil => simp [parity]
  | cons i l ih => simp only [List.foldr_cons, parity_toggle, ih, parity, Bool.xor_assoc]

-- A selector may skip irrelevant laws. No trust in the choice or its minimality.
def combine : List Law → List Bool → Law
  | [], _ | _, [] => ([], false)
  | a :: rest, bit :: mask =>
    if bit then merge a (combine rest mask) else combine rest mask

theorem combined_law (x : State) (laws : List Law) (mask : List Bool)
    (h : laws.all (holds x) = true) :
    parity x (combine laws mask).1 = (combine laws mask).2 := by
  induction laws generalizing mask with
  | nil => rfl
  | cons a rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have head : parity x a.1 = a.2 := beq_iff_eq.mp h.1
    cases mask with
    | nil => rfl
    | cons bit tail =>
      cases bit with
      | false => exact ih tail h.2
      | true =>
        change parity x (a.1.foldr toggle (combine rest tail).1) = (a.2 ^^ (combine rest tail).2)
        rw [parity_merge, head, ih tail h.2]

theorem obstruction (laws : List Law) (mask : List Bool)
    (cert : combine laws mask = ([], true)) : ¬ Nonempty (World laws) := by
  rintro ⟨w⟩
  have h := combined_law w.state laws mask w.agrees
  rw [cert] at h
  contradiction

-- Rephasing the variables changes the charges by a coboundary.
def shift (z : State) (a : Law) : Law := (a.1, a.2 ^^ parity z a.1)

theorem parity_add (x z : State) (l : List Nat) :
    parity (fun i => x i ^^ z i) l = (parity x l ^^ parity z l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [parity, ih]
    cases x i <;> cases z i <;> cases parity x l <;> cases parity z l <;> rfl

def transport {laws : List Law} (w : World laws) (z : State) :
    World (laws.map (shift z)) where
  state i := w.state i ^^ z i
  agrees := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    have h : parity w.state a.1 = a.2 := beq_iff_eq.mp (List.all_eq_true.mp w.agrees a ha)
    apply beq_iff_eq.mpr
    simp only [shift, parity_add, h]

theorem shift_twice (laws : List Law) (z : State) :
    (laws.map (shift z)).map (shift z) = laws := by
  induction laws with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, ih, shift, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem same_sector (laws : List Law) (z : State) :
    Nonempty (World laws) ↔ Nonempty (World (laws.map (shift z))) := by
  constructor
  · exact fun ⟨w⟩ => ⟨transport w z⟩
  · rintro ⟨w⟩
    have h := transport w z
    rw [shift_twice] at h
    exact ⟨h⟩

end Worlds

namespace Worlds

theorem zero_sector (laws : List Law) :
    Nonempty (World laws) ↔ ∃ z, (laws.map (shift z)).all (fun a => !a.2) = true := by
  constructor
  · rintro ⟨w⟩
    refine ⟨w.state, List.all_eq_true.mpr ?_⟩
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    have h : parity w.state r.1 = r.2 := beq_iff_eq.mp (List.all_eq_true.mp w.agrees r hr)
    simp [shift,h]
  · rintro ⟨z,h⟩
    refine ⟨z,List.all_eq_true.mpr ?_⟩
    intro a ha
    have p := List.all_eq_true.mp h _ (List.mem_map_of_mem (f := shift z) ha)
    change (! (a.2 ^^ parity z a.1)) = true at p
    apply beq_iff_eq.mpr
    revert p
    cases a.2 <;> cases parity z a.1 <;> decide

end Worlds
