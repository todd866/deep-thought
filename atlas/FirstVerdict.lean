import Mathlib

/-! Retain the first non-silent verdict. Only repetitions of that same
verdict are bounded, including the initial write. -/
namespace DeepThought.FirstVerdict
open Function
open scoped Classical
noncomputable section

variable {A Q : Type} {r : A → ℕ}
abbrev Driver (A Q : Type) := Option A → Equiv.Perm Q
abbrev Bank (r : A → ℕ) := Option (Σ a, Fin (r a))

-- i counts repeats after the initial write. Other readings cost no repeats.
inductive Seen (u : Driver A Q) (b : Q) (a : A) : ℕ → Q → Prop
| write (k : ℕ) : Seen u b a 0 (u (some a) ((u none)^[k] b))
| repeatAt {i q} : Seen u b a i q → Seen u b a (i+1) (u (some a) q)
| other {i q} (c : Option A) : c ≠ some a → Seen u b a i q → Seen u b a i (u c q)

structure Keeps (r : A → ℕ) (u : Driver A Q) (b : Q) (showing : Q → Option A) : Prop where
  silent : ∀ k : ℕ, showing ((u none)^[k] b) = none
  safe : ∀ a i q, Seen u b a i q → i < r a → showing q = some a

variable {u : Driver A Q} {b : Q} {out : Q → Option A} {a : A} {i j : ℕ}

def stage (u : Driver A Q) (b : Q) (a : A) (i : ℕ) := (u (some a))^[i+1] b

theorem visit (u : Driver A Q) (b : Q) (a : A) (i : ℕ) :
    Seen u b a i (stage u b a i) := by
  induction i with
  | zero => exact Seen.write 0
  | succ i ih =>
    unfold stage
    rw [iterate_succ_apply']
    exact ih.repeatAt

theorem advance {q : Q} (h : Seen u b a i q) (n : ℕ) :
    Seen u b a (i+n) ((u (some a))^[n] q) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply']
    exact ih.repeatAt

-- Finite tests from a fresh blank. After i+1 equal verdicts, insert one
-- different input, then resume the original one up to its budget.
structure Checks (r : A → ℕ) (u : Driver A Q) (b : Q) (out : Q → Option A) : Prop where
  start : out b = none
  pause : out (u none b) = none
  straight : ∀ a i, i < r a → out (stage u b a i) = some a
  insert : ∀ a i c, c ≠ some a → ∀ n, i+n < r a →
    out ((u (some a))^[n] (u c (stage u b a i))) = some a

theorem necessary (h : Keeps r u b out) : Checks r u b out := by
  refine ⟨h.silent 0,h.silent 1,fun a i => h.safe _ _ _ (visit u b a i),?_⟩
  intro a i c ne n bound
  exact h.safe _ _ _ (advance ((visit u b a i).other c ne) n) bound

variable (s : Checks r u b out)
include s

theorem blank : out b = none := s.start

theorem label (h : i < r a) : out (stage u b a i) = some a :=
  s.straight a i h

theorem apart (lt : i < j) (bound : j < r a) : stage u b a i ≠ stage u b a j := by
  intro eq
  unfold stage at eq
  rw [show j+1 = i+1+(j-i) by omega,iterate_add_apply _ (i+1) (j-i)] at eq
  have e := ((u (some a)).injective.iterate (i+1)) eq
  have e' : b = stage u b a (j-i-1) := by
    unfold stage
    rwa [show j-i-1+1 = j-i by omega]
  have h := congrArg out e'
  rw [blank s,label s (by omega)] at h
  contradiction

def embed (r : A → ℕ) (u : Driver A Q) (b : Q) : Bank r → Q
  | none => b
  | some ⟨a,i⟩ => stage u b a i.val

theorem distinct : Injective (embed r u b) := by
  rintro (_ | ⟨x,k⟩) (_ | ⟨y,l⟩) eq
  · rfl
  · have h := congrArg out eq
    simp [embed,blank s,label s l.isLt] at h
  · have h := congrArg out eq
    simp [embed,blank s,label s k.isLt] at h
  · change stage u b x k.val = stage u b y l.val at eq
    have h := congrArg out eq
    rw [label s k.isLt,label s l.isLt] at h
    cases Option.some.inj h
    have hk : k = l := by
      rcases lt_trichotomy k.val l.val with h|h|h
      · exact (apart s h l.isLt eq).elim
      · exact Fin.ext h
      · exact (apart s h k.isLt eq.symm).elim
    rw [hk]

omit s
variable [Fintype A]

theorem size (r : A → ℕ) : Fintype.card (Bank r) = (∑ a, r a) + 1 := by
  simp [Bank,Fintype.card_sigma]

include s in
theorem lower [Fintype Q] : (∑ a, r a) + 1 ≤ Fintype.card Q := by
  rw [← size]
  exact Fintype.card_le_of_injective _ (distinct s)

def slot (r : A → ℕ) (a : A) (i : ℕ) : Bank r :=
  if h : i < r a then some ⟨a,⟨i,h⟩⟩ else none

def move (r : A → ℕ) (c : Option A) : Bank r → Bank r
  | none => c.bind (fun a => slot r a 0)
  | some ⟨a,i⟩ => if c = some a then slot r a (i.val+1) else some ⟨a,i⟩

def display (r : A → ℕ) (q : Bank r) := q.map Sigma.fst

omit [Fintype A] in
theorem onto (pos : ∀ a, 0 < r a) (c : Option A) : Surjective (move r c) := by
  rintro (_ | ⟨a,⟨i,hi⟩⟩)
  · cases c with
    | none => exact ⟨none,rfl⟩
    | some x =>
      have h := pos x
      refine ⟨some ⟨x,⟨r x-1,by omega⟩⟩,?_⟩
      simp [move,slot,show r x-1+1 = r x by omega]
  · by_cases e : c = some a
    · subst c
      cases i with
      | zero => exact ⟨none,by simp [move,slot,hi]⟩
      | succ i => exact ⟨some ⟨a,⟨i,by omega⟩⟩,by simp [move,slot,hi]⟩
    · exact ⟨some ⟨a,⟨i,hi⟩⟩,by simp [move,e]⟩

def wheel (pos : ∀ a, 0 < r a) : Driver A (Bank r) := fun c =>
  Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr (onto pos c),onto pos c⟩

theorem idle (pos : ∀ a, 0 < r a) (k : ℕ) : (wheel pos none)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',ih]; rfl

theorem track (pos : ∀ a, 0 < r a) {q : Bank r} (h : Seen (wheel pos) none a i q)
    (bound : i < r a) : q = slot r a i := by
  induction h with
  | write k => rw [idle]; rfl
  | @repeatAt j y _ ih =>
    rw [ih (by omega)]
    change move r (some a) (slot r a j) = _
    simp [slot,move,show j < r a by omega]
  | @other j y c ne _ ih =>
    rw [ih bound]
    change move r c (slot r a j) = _
    simp [slot,move,bound,ne]

theorem achieves (pos : ∀ a, 0 < r a) :
    Keeps r (wheel pos) none (display r) := by
  refine ⟨fun k => by rw [idle]; rfl,?_⟩
  intro x j q seen bound
  rw [track pos seen bound]
  simp [display,slot,bound]

-- At the minimum there is no freedom to move the hidden age on a foreign input.
variable [Fintype Q] (tight : Fintype.card Q = (∑ a, r a) + 1)
include s tight

theorem covers : Bijective (embed r u b) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨distinct s,(size r).trans tight.symm⟩

theorem only_blank {q : Q} (h : out q = none) : q = b := by
  obtain ⟨_ | ⟨a,i⟩,rfl⟩ := (covers s tight).2 q
  · rfl
  · simp [embed,label s i.isLt] at h

theorem only_stage {q : Q} (h : out q = some a) :
    ∃ j < r a, q = stage u b a j := by
  obtain ⟨_ | ⟨x,k⟩,rfl⟩ := (covers s tight).2 q
  · simp [embed,blank s] at h
  · simp only [embed,label s k.isLt,Option.some.injEq] at h
    subst x
    exact ⟨_,k.isLt,rfl⟩

-- For a fixed input the blank must have a predecessor. Every other candidate
-- is already obliged to display a verdict after this step.
theorem release (pos : 0 < r a) : stage u b a (r a) = b := by
  obtain ⟨p,hp⟩ := (u (some a)).surjective b
  obtain ⟨_ | ⟨x,k⟩,rfl⟩ := (covers s tight).2 p
  · have h := label s pos
    change out (u (some a) b) = _ at h
    change u (some a) b = b at hp
    rw [hp,blank s] at h
    contradiction
  change u (some a) (stage u b x k.val) = b at hp
  by_cases e : a = x
  · subst x
    have hs : stage u b a (k.val+1) = b := by
      unfold stage
      rw [iterate_succ_apply']
      exact hp
    by_cases last : k.val+1 = r a
    · rwa [← last]
    have h := label s (show k.val+1 < r a by omega)
    rw [hs,blank s] at h
    contradiction
  have h := s.insert x k.val (some a) (by simpa) 0 k.isLt
  rw [iterate_zero_apply] at h
  rw [hp,blank s] at h
  contradiction

-- Any apparently older position can be driven back to blank too soon.
theorem no_jump {c : Option A} (ne : c ≠ some a)
    (hj : j < r a) (eq : u c (stage u b a i) = stage u b a j) : j ≤ i := by
  by_contra! lt
  have h := s.insert a i c ne (r a-j) (by omega)
  rw [eq] at h
  have tail : (u (some a))^[r a-j] (stage u b a j) = b := by
    unfold stage
    rw [← iterate_add_apply,show r a-j+(j+1) = r a+1 by omega]
    exact release s tight (by omega)
  rw [tail,blank s] at h
  contradiction

theorem fixed {c : Option A} (ne : c ≠ some a) (bound : i < r a) :
    u c (stage u b a i) = stage u b a i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have h := s.insert a i c ne 0 bound
    rw [iterate_zero_apply] at h
    obtain ⟨j,hj,eq⟩ := only_stage s tight h
    rcases (no_jump s tight ne hj eq).eq_or_lt with e|lt
    · rwa [e] at eq
    have clash := (u c).injective (eq.trans (ih j lt hj).symm)
    exact (apart s lt bound clash.symm).elim

theorem wait_blank (k : ℕ) : (u none)^[k] b = b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',ih,only_blank s tight s.pause]

-- This identifies the state, not just the output, after arbitrary interleavings.
theorem forced_age {q : Q} (seen : Seen u b a i q) (bound : i < r a) :
    q = stage u b a i := by
  induction seen with
  | write k =>
    rw [wait_blank s tight k]
    rfl
  | @repeatAt j y _ ih =>
    rw [ih (by omega)]
    unfold stage
    rw [iterate_succ_apply' _ (j+1)]
  | @other j y c ne _ ih =>
    rw [ih bound,fixed s tight ne bound]

theorem sufficient : Keeps r u b out := by
  refine ⟨fun k => by rw [wait_blank s tight k,blank s],?_⟩
  intro x j q seen bound
  rw [forced_age s tight seen bound,label s bound]

theorem rigid (pos : ∀ a, 0 < r a) (c : Option A) (p : Bank r) :
    u c (embed r u b p) = embed r u b (move r c p) := by
  rcases p with _|⟨x,k⟩
  · cases c with
    | none => exact only_blank s tight s.pause
    | some a =>
      change u (some a) b = embed r u b (slot r a 0)
      rw [slot,dite_eq_left (pos a)]
      rfl
  · by_cases ne : c = some x
    · subst c
      rw [move,ite_eq_left rfl,embed]
      have step : u (some x) (stage u b x k.val) = stage u b x (k.val+1) := by
        unfold stage
        rw [iterate_succ_apply' _ (k.val+1)]
      rw [step,slot]
      split
      · rfl
      · rw [show k.val+1 = r x by omega,release s tight (pos x)]
        rfl
    · rw [move,ite_eq_right ne,embed,fixed s tight ne k.isLt]

omit s tight
-- A reversible source may drive the recorder without a stored input tape.
-- The just-computed source state supplies the signal to both directions.
def attach {X : Type} (F : Equiv.Perm X) (signal : X → Option A) (u : Driver A Q) :
    Equiv.Perm (X × Q) where
  toFun p := (F p.1, u (signal (F p.1)) p.2)
  invFun p := (F.symm p.1, (u (signal p.1)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

-- Four states with two verdicts, one more state than the minimum.
-- On true the cycle is blank → true → false → spare false → blank.
def spare : Driver Bool (Fin 4)
  | none => Equiv.refl _
  | some false => Equiv.swap 0 2
  | some true => Equiv.addRight 1

def readFour (q : Fin 4) : Option Bool :=
  if q = 0 then none else some (decide (q = 1))

theorem passes_short : Checks (fun _ => 1) spare 0 readFour := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro a i hi
    have : i = 0 := by omega
    subst i
    cases a <;> decide
  · intro a i c ne n hi
    have : i = 0 := by omega
    subst i
    have : n = 0 := by omega
    subst n
    cases a <;> rcases c with _|(_|_) <;> first | contradiction | decide

theorem forgets : ¬ Keeps (fun _ => 1) spare 0 readFour := by
  intro h
  have e := (visit spare 0 false 0).other (some true) (by decide)
  have v := h.safe _ _ _ (e.other (some true) (by decide)) (by decide)
  have no : readFour (spare (some true) (spare (some true) (stage spare 0 false 0))) ≠
      some false := by decide
  exact no v
end
end DeepThought.FirstVerdict
