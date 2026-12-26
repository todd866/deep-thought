import Mathlib
namespace DeepThought.GoalTape

abbrev Tape := ℤ → Bool
structure World where
  time : ℤ
  fallback : Tape
  goal : Tape
  gate : Tape
  memory : Tape

def act (w : World) (i : ℤ) := if w.gate i then w.goal i else w.fallback i

def write (w : World) (i : ℤ) : World :=
  { w with memory := fun j => if j = i then w.memory j ^^ act w j else w.memory j }

theorem undo (w : World) (i : ℤ) : write (write w i) i = w := by
  suffices h : (write (write w i) i).memory = w.memory by
    change World.mk _ _ _ _ (write (write w i) i).memory = _
    rw [h]
    rfl
  funext j
  by_cases e : j = i
  · subst j
    simp only [write, ite_true, eq_self_iff_true]
    change ((w.memory i ^^ act w i) ^^ act w i) = w.memory i
    cases w.memory i <;> cases act w i <;> rfl
  · simp [write, e]

def step (w : World) : World := { write w w.time with time := w.time+1 }
def back (w : World) : World := { write w (w.time-1) with time := w.time-1 }

theorem backStep (w : World) : back (step w) = w := by
  change World.mk (w.time+1-1) _ _ _ (write (step w) (w.time+1-1)).memory = _
  rw [show w.time+1-1 = w.time by omega]
  exact undo w w.time

theorem stepBack (w : World) : step (back w) = w := by
  change World.mk (w.time-1+1) _ _ _ (write (back w) (w.time-1)).memory = _
  rw [sub_add_cancel]
  exact undo w (w.time-1)

def init (f g mask : Tape) : World := ⟨0,f,g,mask,fun _ => false⟩

def run (f g mask : Tape) (n : ℕ) := step^[n] (init f g mask)

theorem fields (f g m : Tape) (n : ℕ) :
    (run f g m n).time = n ∧ (run f g m n).fallback = f ∧
    (run f g m n).goal = g ∧ (run f g m n).gate = m := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have e : run f g m (n+1) = step (run f g m n) := Function.iterate_succ_apply' _ _ _
    rw [e]
    simp [step, write, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]

theorem record (f g m : Tape) (n : ℕ) (i : ℤ) :
    (run f g m n).memory i =
      if 0 ≤ i ∧ i < n then (if m i then g i else f i) else false := by
  induction n with
  | zero => simp [run,init]
  | succ n ih =>
    have e : run f g m (n+1) = step (run f g m n) := Function.iterate_succ_apply' _ _ _
    obtain ⟨ht,hf,hg,hm⟩ := fields f g m n
    rw [e]
    simp only [step,write,act,ht,hf,hg,hm,ih]
    by_cases eq : i = n
    · subst i; simp
    · rw [ite_eq_right eq]
      split_ifs <;> first | rfl | omega

theorem sameHistory (f m m' : Tape) (n : ℕ) :
    (run f f m n).memory = (run f f m' n).memory := by
  funext i
  simp [record]

def controls (f m : Tape) (n : ℕ) (s : Set ℤ) :=
  ∀ target : Tape, ∃ g : Tape, ∀ i ∈ s, (run f g m n).memory i = target i

theorem exactControl (f m : Tape) (n : ℕ) (s : Set ℤ) :
    controls f m n s ↔ ∀ i ∈ s, 0 ≤ i ∧ i < n ∧ m i = true := by
  constructor
  · intro h i hi
    obtain ⟨g,hg⟩ := h (fun _ => true)
    obtain ⟨k,hk⟩ := h (fun _ => false)
    have a := hg i hi
    have b := hk i hi
    rw [record] at a b
    by_cases e : 0 ≤ i ∧ i < n
    · refine ⟨e.1,e.2,?_⟩
      cases hm : m i <;> simp_all
    · simp [e] at a
  · intro h target
    refine ⟨target, fun i hi => ?_⟩
    obtain ⟨a,b,c⟩ := h i hi
    simp [record,a,b,c]

theorem probe (f m : Tape) (n : ℕ) (i : ℤ) (hi : 0 ≤ i ∧ i < n) :
    ((run f f m n).memory i ^^ (run f (fun j => !f j) m n).memory i) = m i := by
  rw [record, record]
  cases hf : f i <;> cases hm : m i <;> simp [hi.1,hi.2]

end DeepThought.GoalTape
