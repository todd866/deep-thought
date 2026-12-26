import Mathlib
namespace DeepThought.GoalRevise
open Finset Function
open scoped Classical
noncomputable section

variable {A U S : Type} (f : U → A → A)

-- All words up to this many further inputs must have correct visible updates.
def good (P : U → S → S) (read : S → A) : ℕ → S → Prop
  | 0, _ => True
  | k+1, s => ∀ u, read (P u s) = f u (read s) ∧ good P read k (P u s)

def works (P : U → S → S) (read : S → A) (H : ℕ) :=
  ∀ x, ∃ s, read s = x ∧ good f P read H s

theorem shorten (P : U → S → S) (read : S → A) (h k : ℕ) (hk : k ≤ h)
    (s : S) : good f P read h s → good f P read k s := by
  induction k generalizing h s with
  | zero => simp [good]
  | succ k ih =>
    cases h with
    | zero => omega
    | succ h =>
      simp only [good]
      exact fun a u => ⟨(a u).1, ih h (by omega) _ (a u).2⟩

variable [Fintype A] [Fintype U] [DecidableEq A]

def pre (u : U) (y : A) := univ.filter (fun x => f u x = y)

def cap : ℕ → A → ℕ
  | 0, _ => 1
  | h+1, y => max 1 (univ.sup fun u => ∑ x ∈ pre f u y, cap h x)

theorem pos (k : ℕ) (x : A) : 1 ≤ cap f k x := by
  cases k with
  | zero => exact le_rfl
  | succ k => rw [cap]; exact le_max_left _ _

theorem room (k : ℕ) (u : U) (y : A) :
    (∑ x ∈ pre f u y, cap f k x) ≤ cap f (k+1) y := by
  rw [cap]
  exact le_trans (le_sup (f := fun v => ∑ x ∈ pre f v y, cap f k x) (mem_univ u))
    (le_max_right _ _)

theorem grows (x : A) : Monotone (fun k => cap f k x) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing x with
  | zero => exact pos f 1 x
  | succ k ih =>
    change cap f (k+1) x ≤ cap f (k+2) x
    rw [cap]
    exact max_le (pos f _ x) (Finset.sup_le_iff.mpr fun u _ =>
      (sum_le_sum (fun y _ => ih y)).trans (room f (k+1) u x))

variable [Fintype S]

def ready (P : U → S → S) (read : S → A) (k : ℕ) :=
  univ.filter (good f P read k)

theorem lowerAt (P : U → S → S) (inj : ∀ u, Injective (P u))
    (read : S → A) (H : ℕ) (ok : works f P read H)
    (h k : ℕ) (budget : h+k ≤ H) (y : A) :
    cap f h y ≤ ((ready f P read k).filter (fun s => read s = y)).card := by
  have one (k : ℕ) (hk : k ≤ H) (y : A) : 1 ≤ ((ready f P read k).filter (fun s => read s = y)).card := by
    obtain ⟨s,hs,hg⟩ := ok y
    exact card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, shorten f P read H k hk s hg⟩,hs⟩⟩
  induction h generalizing y k with
  | zero => exact one k (by omega) y
  | succ h ih =>
    rw [cap]
    refine max_le (one k (by omega) y) (Finset.sup_le_iff.mpr fun u _ => ?_)
    have count := sum_le_sum (s := pre f u y) (fun x _ => ih (k+1) (by omega) x)
    rw [sum_card_fiberwise_eq_card_filter _ _ read] at count
    refine count.trans ?_
    rw [← card_image_of_injective _ (inj u)]
    apply card_le_card
    intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hg,he⟩ := mem_filter.mp hs
    have a : good f P read (k+1) s := (mem_filter.mp hg).2
    rw [good] at a
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (a u).2⟩,
      (a u).1.trans (mem_filter.mp he).2⟩

theorem lower (P : U → S → S) (inj : ∀ u, Injective (P u))
    (read : S → A) (H : ℕ) (ok : works f P read H) :
    ∑ y, cap f H y ≤ Fintype.card S := by
  have h := sum_le_sum (s := univ) fun y _ => lowerAt f P inj read H ok H 0 le_rfl y
  rw [sum_card_fiberwise_eq_card_filter _ _ read] at h
  exact h.trans (card_le_univ _)

abbrev Bank (H : ℕ) := Σ x, Fin (cap f H x)

def active (H h : ℕ) (s : Bank f H) : Prop := s.2.val < cap f h s.1

theorem activeCount (H h : ℕ) (le : h ≤ H) (u : U) (y : A) :
    (univ.filter (fun s : Bank f H => active f H h s ∧ f u s.1 = y)).card =
      ∑ x ∈ pre f u y, cap f h x := by
  rw [card_filter,Fintype.sum_sigma]
  unfold pre
  rw [sum_filter]
  refine sum_congr rfl (fun x _ => ?_)
  by_cases e : f u x = y
  · simp only [active,e,and_true,ite_true]
    rw [← card_filter]
    conv_rhs => rw [← card_range (cap f h x)]
    refine card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact mem_range.mpr (mem_filter.mp hi).2
    · exact fun _ _ _ _ eq => Fin.ext eq
    · intro i hi
      have b := mem_range.mp hi
      exact ⟨⟨i,b.trans_le (grows f x le)⟩,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
  · simp [e]

-- Rank by first available depth, breaking ties by an arbitrary fixed numbering.
def birth (H : ℕ) (s : Bank f H) := Nat.find (show ∃ h, active f H h s from ⟨H,s.2.isLt⟩)

theorem byBirth (H h : ℕ) (s : Bank f H) : birth f H s ≤ h ↔ active f H h s := by
  unfold birth
  constructor
  · intro b
    exact lt_of_lt_of_le (Nat.find_spec (show ∃ j, active f H j s from ⟨H,s.2.isLt⟩)) (grows f s.1 b)
  · exact fun a => Nat.find_min' _ a

def key (H : ℕ) (s : Bank f H) :=
  birth f H s * Fintype.card (Bank f H) + (Fintype.equivFin _ s).val

theorem earlier (H : ℕ) (s t : Bank f H) (b : birth f H s < birth f H t) :
    key f H s < key f H t := by
  have a := Nat.mul_le_mul_right (Fintype.card (Bank f H)) b
  change (birth f H s+1)*_ ≤ _ at a
  rw [Nat.add_mul,one_mul] at a
  have z := (Fintype.equivFin _ s).isLt
  unfold key
  omega

theorem uniqueKey (H : ℕ) : Injective (key f H) := by
  intro s t e
  rcases lt_trichotomy (birth f H s) (birth f H t) with lt|eq|gt
  · exact (ne_of_lt (earlier f H _ _ lt) e).elim
  · unfold key at e
    rw [eq] at e
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel e))
  · exact (ne_of_lt (earlier f H _ _ gt) e.symm).elim

def before (H : ℕ) (u : U) (s : Bank f H) :=
  univ.filter (fun t : Bank f H => key f H t < key f H s ∧ f u t.1 = f u s.1)

theorem rankBound (H h : ℕ) (le : h ≤ H) (u : U) (s : Bank f H)
    (hon : active f H h s) : (before f H u s).card < cap f (h+1) (f u s.1) := by
  apply lt_of_lt_of_le _ (room f h u (f u s.1))
  rw [← activeCount f H h le]
  apply card_lt_card
  refine ⟨fun t ht => ?_,fun sub => ?_⟩
  · obtain ⟨_,lt,eq⟩ := mem_filter.mp ht
    have b : birth f H t ≤ birth f H s :=
      le_of_not_gt (fun g => lt_asymm lt (earlier f H _ _ g))
    exact mem_filter.mpr ⟨mem_univ _,(byBirth f H h t).mp
      (b.trans ((byBirth f H h s).mpr hon)),eq⟩
  · have hx := sub (mem_filter.mpr ⟨mem_univ s,hon,rfl⟩)
    exact lt_irrefl _ (mem_filter.mp hx).2.1

theorem strict (H : ℕ) (u : U) (s t : Bank f H) (e : f u s.1 = f u t.1)
    (lt : key f H s < key f H t) :
    (before f H u s).card < (before f H u t).card := by
  apply card_lt_card
  refine ⟨fun v hv => ?_,fun sub => ?_⟩
  · obtain ⟨_,a,b⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _,a.trans lt,b.trans e⟩
  · have hx := sub (mem_filter.mpr ⟨mem_univ s,lt,e⟩)
    exact lt_irrefl _ (mem_filter.mp hx).2.1

theorem plan (H : ℕ) (u : U) :
    ∃ P : Equiv.Perm (Bank f H), ∀ h < H, ∀ s, active f H h s →
      (P s).1 = f u s.1 ∧ active f H (h+1) (P s) := by
  let D := {s : Bank f H | ∃ h < H, active f H h s}
  have bound (s : D) : (before f H u s.val).card < cap f H (f u s.val.1) := by
    obtain ⟨h,lt,a⟩ := s.property
    exact (rankBound f H h lt.le u s.val a).trans_le (grows f _ lt)
  let dest (s : D) : Bank f H := ⟨f u s.val.1,(⟨_,bound s⟩ : Fin _)⟩
  have inj : Injective dest := by
    intro s t e
    have same : f u s.val.1 = f u t.val.1 := congrArg Sigma.fst e
    have tie : (before f H u s.val).card = (before f H u t.val).card :=
      congrArg (fun z : Bank f H => z.2.val) e
    rcases lt_trichotomy (key f H s.val) (key f H t.val) with a|a|a
    · exact (ne_of_lt (strict f H u _ _ same a) tie).elim
    · exact Subtype.ext (uniqueKey f H a)
    · exact (ne_of_lt (strict f H u _ _ same.symm a) tie.symm).elim
  let e := Equiv.ofInjective dest inj
  refine ⟨e.extendSubtype,fun h lt s a => ?_⟩
  have hs : s ∈ D := ⟨h,lt,a⟩
  rw [Equiv.extendSubtype_apply_of_mem e s hs]
  exact ⟨rfl,rankBound f H h lt.le u s a⟩

theorem upper (H : ℕ) :
    ∃ P : U → Equiv.Perm (Bank f H),
      works f (fun u => P u) Sigma.fst H ∧
      Fintype.card (Bank f H) = ∑ y, cap f H y := by
  choose P law using plan f H
  have allGood (k h : ℕ) (le : h+k ≤ H) (s : Bank f H)
      (a : active f H h s) : good f (fun u => P u) Sigma.fst k s := by
    induction k generalizing h s with
    | zero => trivial
    | succ k ih =>
      rw [good]
      intro u
      obtain ⟨e,b⟩ := law u h (by omega) s a
      exact ⟨e,ih (h+1) (by omega) _ b⟩
  refine ⟨P,?_,by simp [Bank,Fintype.card_sigma]⟩
  intro x
  let s : Bank f H := ⟨x,⟨0,pos f H x⟩⟩
  exact ⟨s,rfl,allGood H 0 (by omega) s (pos f 0 x)⟩

-- One command resets a bit to false. The other changes its polarity.
def flipReset (u x : Bool) := if u then !x else false

theorem fibonacciStep (h : ℕ) :
    cap flipReset (h+1) false = cap flipReset h false + cap flipReset h true ∧
    cap flipReset (h+1) true = cap flipReset h false := by
  have a := pos flipReset h false
  have b := pos flipReset h true
  simp only [cap]
  simp [pre,flipReset,sum_filter,show (univ : Finset Bool) = {false,true} by decide]
  omega

theorem fibonacci (h : ℕ) :
    cap flipReset h false = Nat.fib (h+2) ∧ cap flipReset h true = Nat.fib (h+1) := by
  induction h with
  | zero => simp [cap]
  | succ h ih =>
    obtain ⟨a,b⟩ := fibonacciStep h
    rw [a,b,ih.1,ih.2,(show Nat.fib (h+1+2) = Nat.fib (h+1) + Nat.fib (h+2) from Nat.fib_add_two)]
    exact ⟨Nat.add_comm _ _, rfl⟩

theorem total (h : ℕ) : ∑ x, cap flipReset h x = Nat.fib (h+3) := by
  rw [show (univ : Finset Bool) = {false,true} by decide, sum_pair (by decide : false ≠ true),
    (fibonacci h).1,(fibonacci h).2,show h+3 = (h+1)+2 by omega,(show Nat.fib (h+1+2) = Nat.fib (h+1) + Nat.fib (h+2) from Nat.fib_add_two)]
  omega

-- A path transmits all previous demand. The two return words may differ.
def follow (a : A) (w : List U) := w.foldl (fun x u => f u x) a

theorem transport (a : A) (w : List U) (h : ℕ) :
    cap f h a ≤ cap f (h+w.length) (follow f a w) := by
  induction w generalizing h a with
  | nil => exact le_rfl
  | cons u w ih =>
    have one : cap f h a ≤ cap f (h+1) (f u a) := by
      have mem : a ∈ pre f u (f u a) := mem_filter.mpr ⟨mem_univ _,rfl⟩
      exact le_trans (single_le_sum (f := cap f h) (fun _ _ => Nat.zero_le _) mem)
        (room f h u _)
    rw [List.length_cons,show h+(w.length+1) = h+1+w.length by omega]
    exact one.trans (ih (f u a) (h+1))

theorem doubling (u : U) (y : A) (v w : List U)
    (a : f u (follow f y v) = y) (b : f u (follow f y w) = y)
    (diff : follow f y v ≠ follow f y w) (h : ℕ) :
    2 * cap f h y ≤ cap f (h+(max v.length w.length+1)) y := by
  let k := h + max v.length w.length
  have p : cap f h y ≤ cap f k (follow f y v) :=
    (transport f y v h).trans (grows f _ (by unfold k; omega))
  have q : cap f h y ≤ cap f k (follow f y w) :=
    (transport f y w h).trans (grows f _ (by unfold k; omega))
  have sub : ({follow f y v,follow f y w} : Finset A) ⊆ pre f u y := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp [pre,a,b]
  have le := (sum_le_sum_of_subset_of_nonneg sub
    (f := cap f k) (fun _ _ _ => Nat.zero_le _)).trans (room f k u y)
  rw [sum_pair diff] at le
  rw [← Nat.add_assoc,two_mul]
  exact (Nat.add_le_add p q).trans le

theorem exponential (u : U) (y : A) (v w : List U)
    (a : f u (follow f y v) = y) (b : f u (follow f y w) = y)
    (diff : follow f y v ≠ follow f y w) (t : ℕ) :
    2^t ≤ cap f (t * (max v.length w.length+1)) y := by
  induction t with
  | zero => exact pos f _ _
  | succ t ih =>
    rw [pow_succ', Nat.succ_mul t]
    exact (Nat.mul_le_mul_left 2 ih).trans (doubling f u y v w a b diff _)

end
end DeepThought.GoalRevise

namespace DeepThought.GoalRevise
open Function

-- Remove the external commands. One tape supplies a programme, the other
-- initially has a blank future. A reset advances only the second tape.
abbrev Tape := ℤ → Bool

def advance : Equiv.Perm Tape where
  toFun s i := s (i+1)
  invFun s i := s (i-1)
  left_inv s := by funext i; change s (i-1+1) = s i; simp
  right_inv s := by funext i; change s (i+1-1) = s i; simp

def toggle : Equiv.Perm Tape where
  toFun s i := if i = 0 then !(s i) else s i
  invFun s i := if i = 0 then !(s i) else s i
  left_inv s := by funext i; by_cases h : i = 0 <;> simp [h]
  right_inv s := by funext i; by_cases h : i = 0 <;> simp [h]

def act (u : Bool) : Equiv.Perm Tape := if u then toggle else advance

def machine : Equiv.Perm (Tape × Tape) where
  toFun p := (advance p.1, act (p.1 0) p.2)
  invFun p := (advance.symm p.1, (act (advance.symm p.1 0)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

def blank (s : Tape) := ∀ i : ℤ, 0 < i → s i = false
def init (x : Bool) : Tape := fun i => if i = 0 then x else false

theorem action (u : Bool) (s : Tape) (b : blank s) :
    act u s 0 = flipReset u (s 0) ∧ blank (act u s) := by
  cases u with
  | false =>
    change s (0+1) = false ∧ ∀ i : ℤ, 0 < i → s (i+1) = false
    exact ⟨b _ (by decide), fun i hi => b _ (by omega)⟩
  | true =>
    refine ⟨?_, fun i hi => ?_⟩
    · simp [act,toggle,flipReset]
    · simp [act,toggle,ne_of_gt hi,b i hi]

def requested (p : Tape) (x : Bool) : ℕ → Bool
  | 0 => x
  | n+1 => flipReset (p n) (requested p x n)

theorem autonomous (p : Tape) (x : Bool) (n : ℕ) :
    let r := (machine^[n]) (p, init x)
    (∀ i : ℤ, r.1 i = p (i+n)) ∧ r.2 0 = requested p x n ∧ blank r.2 := by
  induction n with
  | zero =>
    simp [requested,init,blank]
    intro i hi
    exact fun e => ((ne_of_gt hi) e).elim
  | succ n ih =>
    rw [iterate_succ_apply']
    let r := (machine^[n]) (p, init x)
    obtain ⟨prog,out,b⟩ := ih
    change (∀ i : ℤ, r.1 (i+1) = p (i+ ↑(n+1 : ℕ))) ∧
      act (r.1 0) r.2 0 = requested p x (n+1) ∧ blank (act (r.1 0) r.2)
    obtain ⟨step,stay⟩ := action (r.1 0) r.2 b
    refine ⟨fun i => (prog (i+1)).trans (congrArg p (by omega)),step.trans ?_,stay⟩
    rw [requested, show r.1 0 = p ↑n by simpa using prog 0, show r.2 0 = requested p x n from out]

end DeepThought.GoalRevise
