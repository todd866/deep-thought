import Mathlib

namespace DeepThought.RegistrationTape
noncomputable section
abbrev Tape := ℤ → Option Bool
abbrev World := Tape × Tape
def blank : Tape := fun _ => none
def toggle (b : Bool) (m : Tape) (i : ℤ) :=
  if i = 0 then Equiv.swap none (some b) (m i) else m i

def write (b : Bool) (m : Tape) := toggle b (fun i => m (i-1))
def erase (b : Bool) (m : Tape) (i : ℤ) := toggle b m (i+1)

theorem undo (b : Bool) (m : Tape) :
    erase b (write b m) = m ∧ write b (erase b m) = m := by
  constructor <;> funext i <;> simp [write,erase,toggle] <;> split <;> simp_all

def emit : Option Bool → Tape → Tape
  | none => id
  | some b => write b

def unemit : Option Bool → Tape → Tape
  | none => id
  | some b => erase b

def step (w : World) : World := (fun i => w.1 (i+1),emit (w.1 0) w.2)
def back (w : World) : World := (fun i => w.1 (i-1),unemit (w.1 (-1)) w.2)

theorem reversible (w : World) : back (step w) = w ∧ step (back w) = w := by
  rcases w with ⟨x,m⟩
  simp [step,back]
  constructor
  · cases x 0 with
    | none => rfl
    | some b => exact (undo b m).1
  · cases x (-1) with
    | none => rfl
    | some b => exact (undo b m).2

def render : List Bool → Tape
  | [] => blank
  | b :: l => write b (render l)

theorem unused (l : List Bool) (i : ℤ) (h : i < 0) : render l i = none := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih =>
    simp [render,write,toggle,ne_of_lt h,ih (i-1) (by omega)]

theorem head (b : Bool) (l : List Bool) : render (b::l) 0 = some b := by
  simp [render,write,toggle,unused l (-1) (by decide)]

theorem address (l : List Bool) (i : ℕ) : render l i = l[i]? := by
  induction l generalizing i with
  | nil => simp [render,blank]
  | cons b l ih =>
    cases i with
    | zero => simpa using head b l
    | succ n =>
      simp [render,write,toggle,show (n:ℤ)+1 ≠ 0 by omega,ih]

theorem faithful : Function.Injective render := by
  intro a b h
  apply List.ext_getElem?
  intro i
  rw [← address,← address,h]

def read : Tape → List Bool := Function.invFun render
def age (m : Tape) := (read m).length

def record : Option Bool → List Bool → List Bool
  | none => id
  | some b => List.cons b

def history (x : Tape) : ℕ → List Bool
  | 0 => []
  | n+1 => record (x n) (history x n)

theorem evolution (x : Tape) (n : ℕ) :
    step^[n] (x,blank) = (fun i => x (i+n), render (history x n)) := by
  induction n with
  | zero => simp [history,render]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    apply Prod.ext
    · funext i
      simp only [step]
      congr 1
      omega
    · simp only [step,zero_add,history]
      cases x n <;> rfl

theorem recover (x : Tape) (n : ℕ) :
    read (step^[n] (x,blank)).2 = history x n := by
  rw [evolution]
  exact Function.leftInverse_invFun faithful _

theorem clock (x : Tape) (n : ℕ) :
    age (step^[n+1] (x,blank)).2 =
      age (step^[n] (x,blank)).2 + if x n = none then 0 else 1 := by
  unfold age
  rw [recover,recover,history]
  cases x n <;> simp [record]

theorem unprepared (m : Tape) (b : Bool) :
    ∃ m', emit (some b) m' = emit none m := ⟨erase b m,(undo b m).2⟩

def shows (l : List Bool) (m : Tape) := ∀ i : ℕ, i ≤ l.length → m i = l[i]?
def ready (k : ℕ) (l : List Bool) (m : Tape) :=
  shows l m ∧ ∀ i : ℤ, -(k:ℤ) ≤ i → i < 0 → m i = none

theorem push (b : Bool) (m : Tape) (l : List Bool) :
    shows (b::l) (write b m) ↔ m (-1) = none ∧ shows l m := by
  have h0 : write b m 0 = some b ↔ m (-1) = none := by
    change Equiv.swap none (some b) (m (-1)) = some b ↔ _
    exact (Equiv.swap none (some b)).injective.eq_iff' (by simp)
  have hs (i : ℕ) : write b m (i+1:ℕ) = m i := by
    simp [write,toggle,show (i:ℤ)+1 ≠ 0 by omega]
  constructor
  · intro h
    refine ⟨h0.mp (by simpa using h 0 (by simp)),fun i hi => ?_⟩
    have q := h (i+1) (by simpa using hi)
    rw [hs] at q
    simpa using q
  · rintro ⟨a,h⟩ i hi
    cases i with
    | zero => simpa using h0.mpr a
    | succ i =>
      rw [hs]
      simpa using h i (by simpa using hi)

theorem prepareStep (k : ℕ) (b : Bool) (m : Tape) (l : List Bool) :
    ready k (b::l) (write b m) ↔ ready (k+1) l m := by
  unfold ready
  rw [push]
  have h (i : ℤ) (hi : i < 0) : write b m i = m (i-1) := by
    simp [write,toggle,ne_of_lt hi]
  constructor
  · rintro ⟨⟨a,c⟩,q⟩
    refine ⟨c,fun i hi il => ?_⟩
    by_cases e : i = -1
    · exact e.symm ▸ a
    have r := q (i+1) (by omega) (by omega)
    rw [h _ (by omega),add_sub_cancel_right] at r
    exact r
  · rintro ⟨c,q⟩
    refine ⟨⟨q _ (by omega) (by omega),c⟩,fun i hi il => ?_⟩
    rw [h i il]
    exact q _ (by omega) (by omega)

theorem preparation (x m : Tape) (n k : ℕ) :
    ready k (history x n) (step^[n] (x,m)).2 ↔ ready (k+(history x n).length) [] m := by
  have src (j : ℕ) (i : ℤ) : (step^[j] (x,m)).1 i = x (i+j) := by
    induction j generalizing i with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      simp only [step,ih]
      congr 1
      omega
  induction n generalizing k with
  | zero => simp [history]
  | succ n ih =>
    rw [Function.iterate_succ_apply',history]
    simp only [step,src,zero_add]
    cases x n with
    | none => exact ih k
    | some b =>
      change ready k (b::history x n) (write b _) ↔ ready (k+(b::history x n).length) [] m
      refine (prepareStep k b _ _).trans ?_
      rw [List.length_cons,show k+((history x n).length+1) = (k+1)+(history x n).length by omega]
      exact ih (k+1)

theorem blanks (x m : Tape) (n : ℕ) :
    shows (history x n) (step^[n] (x,m)).2 ↔
      ∀ i : ℤ, -((history x n).length:ℤ) ≤ i → i ≤ 0 → m i = none := by
  have h := preparation x m n 0
  simp only [zero_add] at h
  constructor
  · intro hs i hi il
    obtain ⟨a,b⟩ := h.mp ⟨hs,fun j p q => by omega⟩
    by_cases e : i = 0
    · subst i; simpa using a 0 (by simp)
    · exact b i hi (by omega)
  · intro p
    refine (h.mpr ?_).1
    refine ⟨?_,fun i hi il => p i hi il.le⟩
    intro i hi
    have : i = 0 := by simpa using hi
    subst i
    simpa using p 0 (by omega) le_rfl

end
end DeepThought.RegistrationTape
