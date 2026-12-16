import Worlds

/- Binary observations at multiple sites. An observation is supplied, never inferred
   from the existence of a solution. A contact may constrain more than two sites. -/
namespace Conventions
open Worlds

variable {X : Type}

def SameFibres (read mark : X → Bool) : Prop :=
  ∀ x y, read x = read y ↔ mark x = mark y

def offset (read mark : X → Bool) (x : X) : Bool := mark x ^^ read x

theorem constant_offset (read mark : X → Bool) (x y : X)
    (h : SameFibres read mark) : offset read mark x = offset read mark y := by
  unfold offset
  have p := h x y
  revert p
  cases read x <;> cases read y <;> cases mark x <;> cases mark y <;> decide

theorem binary_fibres (read mark : X → Bool) (sample : X) :
    SameFibres read mark ↔ ∃ b, ∀ x, mark x = (b ^^ read x) := by
  constructor
  · intro h
    refine ⟨offset read mark sample, fun x => ?_⟩
    rw [constant_offset read mark sample x h]
    unfold offset
    cases mark x <;> cases read x <;> rfl
  · rintro ⟨b,h⟩ x y
    rw [h, h]
    cases b <;> cases read x <;> cases read y <;> decide

structure Atlas (read : Nat → X → Bool) (laws : List Law) where
  mark : Nat → X → Bool
  faithful : ∀ i, SameFibres (read i) (mark i)
  compatible : ∀ x, laws.all (holds (fun i => offset (read i) (mark i) x)) = true

-- Equivalent for every nonempty state space and every supplied family of cuts.
theorem gluing (read : Nat → X → Bool) (laws : List Law) (sample : X) :
    Nonempty (Atlas read laws) ↔ Nonempty (World laws) := by
  constructor
  · rintro ⟨a⟩
    exact ⟨⟨_, a.compatible sample⟩⟩
  · rintro ⟨w⟩
    let mark := fun (i : Nat) (x : X) => w.state i ^^ read i x
    refine ⟨mark, fun i => (binary_fibres _ _ sample).mpr ⟨w.state i, fun _ => rfl⟩, ?_⟩
    intro x
    have e : (fun i => offset (read i) (mark i) x) = w.state := by
      funext i
      simp [offset, mark]
    rw [e]
    exact w.agrees

-- Two-phase dynamics. A reversible toggle preserves the registered observations
-- precisely when its displacement has zero parity on every tested boundary.
def silent (laws : List Law) (v : State) :=
  ∀ a ∈ laws, parity v a.1 = false

def tick (v x : State) : State := fun i => x i ^^ v i

theorem reversible (v x : State) : tick v (tick v x) = x := by
  funext i
  simp [tick]

theorem locks_iff {laws : List Law} (w : World laws) (v : State) :
    laws.all (holds (tick v w.state)) = true ↔ silent laws v := by
  rw [List.all_eq_true]
  unfold silent
  have h : ∀ a ∈ laws, holds (tick v w.state) a = true ↔ parity v a.1 = false := by
    intro a ha
    have p : parity w.state a.1 = a.2 := beq_iff_eq.mp (List.all_eq_true.mp w.agrees a ha)
    unfold holds tick
    rw [beq_iff_eq, parity_add, p]
    cases a.2 <;> cases parity v a.1 <;> decide
  exact ⟨fun f a ha => (h a ha).mp (f a ha), fun f a ha => (h a ha).mpr (f a ha)⟩

end Conventions

namespace Conventions
open Worlds

def pulse : State := fun _ => true

theorem pulse_parity (s : List Nat) :
    parity pulse s = decide (s.length % 2 = 1) := by
  induction s with
  | nil => rfl
  | cons i l ih =>
    rw [parity, ih, List.length_cons]
    by_cases h : l.length % 2 = 1
    · have h' : (l.length + 1) % 2 ≠ 1 := by omega
      simp [pulse, h, h']
    · have h' : (l.length + 1) % 2 = 1 := by omega
      simp [pulse, h, h']

-- Every d-simplex has d+1 codimension-one faces. The same coherent
-- oscillation is invisible in odd dimensions and visible in even ones.
theorem uniform_pulse_iff {laws : List Law} (w : World laws) (d : Nat)
    (present : laws ≠ []) (arity : ∀ a ∈ laws, a.1.length = d + 1) :
    laws.all (holds (tick pulse w.state)) = true ↔ d % 2 = 1 := by
  rw [locks_iff]
  constructor
  · intro h
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil laws present
    have p := h a ha
    rw [pulse_parity, arity a ha, decide_eq_false_iff_not] at p
    omega
  · intro h a ha
    rw [pulse_parity, arity a ha, decide_eq_false_iff_not]
    omega

end Conventions
