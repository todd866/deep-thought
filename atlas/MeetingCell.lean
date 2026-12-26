import Mathlib

namespace DeepThought.MeetingCell
open Function

abbrev Partial (n : ℕ) := Fin n → Option Bool
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Visit (n : ℕ) := Fin n × Bool
variable {n : ℕ}

def empty : Partial n := fun _ => none

def write (x : Partial n) (e : Visit n) : Partial n := update x e.1 (some e.2)

def answer (f : Bits n → Bool) (x : Partial n) : Option Bool :=
  if ∀ i, x i ≠ none then some (f fun i => (x i).getD false) else none

def essential (f : Bits n → Bool) :=
  ∀ i, ∃ y : Bits n, Injective (fun b : Bool => f (update y i b))

-- The device may hide arbitrary state. Its only public response is
-- "incomplete" or one bit, and updates have no outside storage.
structure Device (n : ℕ) (S : Type) where
  start : S
  act : S → Visit n → S
  display : S → Option Bool

variable {S : Type} (M : Device n S) (f : Bits n → Bool)

def correct : Prop := ∀ w : List (Visit n),
  M.display (w.foldl M.act M.start) = answer f (w.foldl write empty)

def load (x : Partial n) : List (Fin n) → List (Visit n)
  | [] => []
  | i :: l => match x i with
    | none => load x l
    | some b => (i,b) :: load x l

theorem overlay (x a : Partial n) (l : List (Fin n)) (i : Fin n) :
    (load x l).foldl write a i =
    if i ∈ l then (x i).or (a i) else a i := by
  induction l generalizing a with
  | nil => simp [load]
  | cons j l ih =>
    rw [load]
    cases h : x j with
    | none =>
      rw [ih]
      by_cases e : i = j
      · subst i; simp [h]
      · simp [e]
    | some b =>
      rw [List.foldl_cons,ih]
      by_cases e : i = j
      · subst i; simp [write,h]
      · simp [write,e]

def prepare (x : Partial n) := load x (List.finRange n)

theorem loaded (x : Partial n) : (prepare x).foldl write empty = x := by
  funext i
  unfold prepare
  rw [overlay]
  cases h : x i <;> simp [empty]

-- Supply all other coordinates as a continuation. It suffices to
-- distinguish the two Boolean values of the coordinate being tested.
def rest (i : Fin n) (y : Bits n) : Partial n :=
  fun j => if j = i then none else some (y j)

theorem probe (x : Partial n) (i : Fin n) (y : Bits n) :
    answer f ((prepare (rest i y)).foldl write x) =
    (x i).map (fun b => f (update y i b)) := by
  let z := (prepare (rest i y)).foldl write x
  have a : z i = x i := by simp [z,prepare,overlay,rest]
  have b (j : Fin n) (ne : j ≠ i) : z j = some (y j) := by
    simp [z,prepare,overlay,rest,ne]
  change answer f z = _
  cases m : x i with
  | none =>
    have no : ¬∀ j, z j ≠ none := fun h => h i (a.trans m)
    simp [answer,no]
  | some t =>
    have full : ∀ j, z j ≠ none := by
      intro j
      by_cases e : j = i
      · simp [e,a,m]
      · simp [b j e]
    have val : (fun j => (z j).getD false) = update y i t := by
      funext j
      by_cases e : j = i
      · simp [e,a,m]
      · simp [b j e,e]
    simp only [answer,ite_eq_left full,val,Option.map_some]

theorem distinguish (ok : correct M f) (all : essential f) :
    Injective (fun x : Partial n => (prepare x).foldl M.act M.start) := by
  intro x z eq
  funext i
  obtain ⟨y,inj⟩ := all i
  have test (w : Partial n) := ok (prepare w ++ prepare (rest i y))
  simp only [List.foldl_append,loaded,probe] at test
  have t := test x
  change (prepare x).foldl M.act M.start = (prepare z).foldl M.act M.start at eq
  rw [eq,test z] at t
  exact (Option.map_injective inj) t.symm

theorem lower [Fintype S] (ok : correct M f) (all : essential f) :
    3 ^ n ≤ Fintype.card S := by
  have h := Fintype.card_le_of_injective _ (distinguish M f ok all)
  simpa [Partial,Fintype.card_fun] using h

-- Use one trit per channel. A third wire symbol carries away the old
-- absence flag. On the supplied data wires only the two bits arrive.
def exchange {A : Type} (i : Fin n) (z : (Fin n → A) × A) :
    (Fin n → A) × A := (update z.1 i z.2, z.1 i)

theorem undo {A : Type} (i : Fin n) :
    Involutive (exchange (A := A) i) := by
  rintro ⟨x,a⟩
  simp [exchange]

theorem independent_ports {A : Type} (x : Fin n → A) (a b : A) (i j : Fin n)
    (ne : i ≠ j) :
    (exchange j ((exchange i (x,a)).1,b)).1 = (exchange i ((exchange j (x,b)).1,a)).1 ∧
    (exchange j ((exchange i (x,a)).1,b)).2 = x j ∧
    (exchange i ((exchange j (x,b)).1,a)).2 = x i := by
  simp [exchange,ne,Ne.symm ne,update_comm ne]

def cell : Device n (Partial n) := ⟨empty,write,answer f⟩

theorem exact_size : correct (cell f) f ∧ Fintype.card (Partial n) = 3 ^ n := by
  exact ⟨fun _ => rfl,by simp [Partial]⟩

def target (x : Bits 3) := xor (x 2) (x 0 && x 1)

theorem three_essential : essential target := by
  intro i
  exact ⟨fun _ => true,by
    intro a b
    fin_cases i <;> cases a <;> cases b <;> decide⟩

theorem twenty_seven (D : Device 3 S) [Fintype S] (ok : correct D target) :
    27 ≤ Fintype.card S := lower D target ok three_essential

-- If a finite reversible port accepts every symbol and never undoes
-- readiness, it cannot create readiness. Apply this to each named port.
theorem no_entry {A : Type} [Finite S] [Finite A] (step : Equiv.Perm (S × A))
    (ready : S → Prop) (closed : ∀ z : S × A, ready z.1 → ready (step z).1)
    (z : S × A) (h : ready (step z).1) : ready z.1 := by
  let T := {p : S × A // ready p.1}
  let g : T → T := fun p => ⟨step p.val, closed p.val p.property⟩
  have inj : Injective g := by
    intro x y e
    exact Subtype.ext (step.injective (congrArg Subtype.val e))
  obtain ⟨t,ht⟩ := Finite.surjective_of_injective inj (⟨step z,h⟩ : T)
  have eq : t.val = z := step.injective (congrArg Subtype.val ht)
  rw [← eq]
  exact t.property

def ready (x : Partial n) := ∀ i, x i ≠ none

theorem stays_ready (x : Partial n) (i : Fin n) (b : Bool) (h : ready x) :
    ready (exchange i (x,some b)).1 := by
  intro j
  by_cases e : j = i
  · simp [exchange,e]
  · simpa [exchange,e] using h j

theorem first_completion (x : Partial n) (i : Fin n) (b : Bool) (h : ¬ready x)
    (done : ready (exchange i (x,some b)).1) : (exchange i (x,some b)).2 = none := by
  change x i = none
  by_contra ne
  apply h
  intro j
  by_cases e : j = i
  · exact e.symm ▸ ne
  · simpa [exchange,e] using done j

def toffoli (x : Bits 3) : Bits 3 := ![x 0, x 1, target x]

theorem gate_undo : Involutive toffoli := by
  intro x
  funext i
  fin_cases i <;> simp [toffoli,target]

-- An affine Boolean function has zero XOR around every parallelogram.
theorem nonlinear : ¬ ∀ x y : Bits 3, xor (target x) (target y) =
    xor (target (fun i => xor (x i) (y i))) (target (fun _ => false)) := by
  intro h
  have z := h ![true,false,false] ![false,true,false]
  revert z
  decide

-- Quotient the directed graph of data-only writes by mutual reachability.
-- Its classes are exactly the subsets of ports that have been filled.
def filled (x : Partial n) : Set (Fin n) := {i | x i ≠ none}

def reaches (x y : Partial n) := ∃ w : List (Visit n), w.foldl write x = y

theorem reach_iff (x y : Partial n) : reaches x y ↔ filled x ⊆ filled y := by
  constructor
  · rintro ⟨w,rfl⟩
    induction w generalizing x with
    | nil => exact Set.Subset.rfl
    | cons e w ih =>
      apply Set.Subset.trans _ (ih (write x e))
      intro i h
      by_cases a : i = e.1
      · simp [filled,write,a]
      · simpa [filled,write,a] using (show x i ≠ none from h)
  · intro h
    refine ⟨prepare y, ?_⟩
    funext i
    simp only [prepare,overlay,List.mem_finRange,ite_true]
    cases b : y i with
    | some a => rfl
    | none =>
      have c : x i = none := by
        by_contra ne
        exact h (show i ∈ filled x from ne) b
      simp [c]

theorem mutually_reachable (x y : Partial n) :
    reaches x y ∧ reaches y x ↔ filled x = filled y := by
  rw [reach_iff,reach_iff]
  exact ⟨fun h => Set.Subset.antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩

theorem every_mask (u : Set (Fin n)) : ∃ x : Partial n, filled x = u := by
  classical
  refine ⟨fun i => if i ∈ u then some false else none,?_⟩
  ext i
  by_cases h : i ∈ u <;> simp [filled,h]

-- Arbitrary histories may revisit the same site. A reader needs only
-- each stream's last visit there. Within-stream order remains relevant.
def latest (i : Fin n) (w : List (Visit n)) : Option Bool :=
  w.reverse.findSome? (fun e => if e.1 = i then some e.2 else none)

theorem slot_history (i : Fin n) (w : List (Visit n)) (x : Partial n) :
    w.foldl write x i = (latest i w).or (x i) := by
  induction w using List.reverseRecOn with
  | nil => simp [latest]
  | append_singleton w e ih =>
    by_cases h : e.1 = i
    · simp [List.foldl_append,write,latest,h]
    · simp [List.foldl_append,write,latest,h,Ne.symm h,ih]

theorem ready_iff_visited (w : List (Visit n)) :
    ready (w.foldl write empty) ↔ ∀ i, ∃ e ∈ w, e.1 = i := by
  unfold ready
  apply forall_congr'
  intro i
  induction w using List.reverseRecOn with
  | nil => simp [empty]
  | append_singleton w e ih =>
    by_cases h : e.1 = i
    · simp [List.foldl_append,write,h]
    · simp [List.foldl_append,write,h,Ne.symm h,ih]

end DeepThought.MeetingCell
