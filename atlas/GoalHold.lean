import Mathlib
namespace DeepThought.GoalHold
open Function
open scoped Classical
noncomputable section

variable {A S : Type} (f : A → A) (H : ℕ)
abbrev Missing := {a : A // a ∉ Set.range f}
abbrev Bank := A ⊕ (Missing f × Fin H)

def tracks (P : S → S) (seed : A → S) (read : S → A) :=
  ∀ a n, n ≤ H → read (P^[n] (seed a)) = f^[n] a

-- Two preparations can meet at different ages only if the younger label has a predecessor.
theorem collision (P : S → S) (rev : Injective P) (seed : A → S) (read : S → A)
    (ok : tracks f H P seed read) (x y : A) (i j : ℕ) (_hi : i ≤ H) (hj : j ≤ H)
    (e : P^[i] (seed x) = P^[j] (seed y)) (lt : i < j) : x ∈ Set.range f := by
  have a : seed x = P^[j-i] (seed y) := by
    apply rev.iterate i
    rw [← iterate_add_apply, Nat.add_sub_of_le lt.le, e]
  have b := congrArg read a
  have zero : read (seed x) = x := ok x 0 (by omega)
  rw [zero, ok y (j-i) (by omega)] at b
  refine ⟨f^[j-i-1] y, ?_⟩
  rw [← iterate_succ_apply' f (j-i-1) y, show (j-i-1).succ = j-i by omega]
  exact b.symm

-- One simultaneous packing of all final preparations and earlier missing starts.
def entry : Bank f H → A := Sum.elim id (fun z => z.1.val)
def depth : Bank f H → ℕ := Sum.elim (fun _ => H) (fun z => z.2.val)
def pack (P : S → S) (seed : A → S) (z : Bank f H) :=
  P^[depth f H z] (seed (entry f H z))

theorem packing (P : S → S) (rev : Injective P)
    (seed : A → S) (read : S → A) (ok : tracks f H P seed read) :
    Injective (pack f H P seed) := by
  let addr := entry f H
  let age := depth f H
  let label (z : Bank f H) := P^[age z] (seed (addr z))
  have cap (z) : age z ≤ H := by
    cases z with
    | inl a => exact le_rfl
    | inr p => exact p.2.isLt.le
  have mono (z w) (e : label z = label w) : age w ≤ age z := by
    by_contra! lt
    have h := collision f H P rev seed read ok _ _ _ _ (cap z) (cap w) e lt
    cases z with
    | inl a => exact (not_lt_of_ge (cap w)) lt
    | inr p => exact p.1.property h
  have inj : Injective label := by
    intro z w e
    have k := le_antisymm (mono w z e.symm) (mono z w e)
    unfold label at e
    rw [k] at e
    have ha := congrArg read (rev.iterate _ e)
    have zero (a) : read (seed a) = a := ok a 0 (Nat.zero_le _)
    rw [zero,zero] at ha
    cases z <;> cases w <;> simp [addr,age,entry,depth] at k ha ⊢
    · exact ha
    · omega
    · omega
    · exact Prod.ext (Subtype.ext ha) (Fin.ext k)
  exact inj

theorem lower [Fintype A] [Fintype S] (P : S → S) (rev : Injective P)
    (seed : A → S) (read : S → A) (ok : tracks f H P seed read) :
    Fintype.card A + Fintype.card (Missing f) * H ≤ Fintype.card S := by
  simpa [Bank] using Fintype.card_le_of_injective _ (packing f H P rev seed read ok)

-- Extend one chosen preimage per attained symbol to a full permutation.
theorem routing [Fintype A] :
    ∃ g : Equiv.Perm A, ∀ x, g x ∈ Set.range f → f x = g x := by
  let pick (y : Set.range f) := Classical.choose y.property
  have correct (y : Set.range f) : f (pick y) = y.val := Classical.choose_spec y.property
  have inj : Injective pick := by
    intro a b e
    exact Subtype.ext ((correct a).symm.trans ((congrArg f e).trans (correct b)))
  let e := Equiv.ofInjective pick inj
  refine ⟨e.extendSubtype.symm, fun x h => ?_⟩
  let y : Set.range f := ⟨e.extendSubtype.symm x,h⟩
  have hy : e.extendSubtype y.val = pick y := by
    rw [Equiv.extendSubtype_apply_of_mem e _ y.property]
    rfl
  have eq : x = pick y := (e.extendSubtype.apply_symm_apply x).symm.trans hy
  exact (congrArg f eq).trans (correct y)

variable (g : Equiv.Perm A)

def next : Bank f H → Bank f H
  | .inl x =>
    if h : g x ∉ Set.range f ∧ 0 < H then
      .inr (⟨g x,h.1⟩,⟨0,h.2⟩)
    else .inl (g x)
  | .inr (y,i) =>
    if h : i.val+1 < H then .inr (y,⟨i.val+1,h⟩) else .inl y.val

def prev : Bank f H → Bank f H
  | .inl y =>
    if h : y ∉ Set.range f ∧ 0 < H then
      .inr (⟨y,h.1⟩,⟨H-1,by omega⟩)
    else .inl (g.symm y)
  | .inr (y,i) =>
    if i.val = 0 then .inl (g.symm y.val)
    else .inr (y,⟨i.val-1,by omega⟩)

theorem backwards : LeftInverse (prev f H g) (next f H g) := by
  rintro (x | ⟨y,i⟩)
  · simp only [next]
    split
    · simp [prev]
    · rename_i h
      rw [prev,dite_eq_right h]
      simp
  · simp only [next]
    split
    · simp [prev]
    · rename_i h
      have b : y.val ∉ Set.range f ∧ 0 < H := ⟨y.property,by omega⟩
      rw [prev,dite_eq_left b]
      have e : (⟨H-1,by omega⟩ : Fin H) = i := Fin.ext (by simp; omega)
      simp [e]

def display : Bank f H → A
  | .inl x => x
  | .inr (y,i) => f^[i.val+1] (g.symm y.val)

theorem chain (x : A) (miss : g x ∉ Set.range f) (i : ℕ) (hi : i < H) :
    (next f H g)^[i+1] (.inl x) = .inr (⟨g x,miss⟩,⟨i,hi⟩) := by
  induction i with
  | zero => simp [next,miss,hi]
  | succ i ih =>
    rw [iterate_succ_apply',ih (by omega)]
    simp [next,hi]

theorem works (route : ∀ x, g x ∈ Set.range f → f x = g x) :
    tracks f H (next f H g) Sum.inl (display f H g) := by
  intro x n hn
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases h : g x ∈ Set.range f
    · have e : next f H g (.inl x) = .inl (f x) := by simp [next,h,route x h]
      rw [iterate_succ_apply, e, iterate_succ_apply f]
      exact ih _ (by omega)
    · rw [chain f H g x h n (by omega)]
      simp [display]

theorem upper [Fintype A] :
    ∃ P : Equiv.Perm (Bank f H), ∃ read : Bank f H → A,
      tracks f H P Sum.inl read ∧
      Fintype.card (Bank f H) = Fintype.card A + Fintype.card (Missing f)*H := by
  obtain ⟨u,hu⟩ := routing f
  let P := Equiv.ofBijective (next f H u)
    ⟨(backwards f H u).injective, Finite.surjective_of_injective (backwards f H u).injective⟩
  exact ⟨P, display f H u, works f H u hu, by simp [Bank]⟩

-- A single observer can decode age from the microstate across all missing starts.
theorem age (P : S → S) (rev : Injective P) (seed : A → S) (read : S → A)
    (ok : tracks f H P seed read) :
    ∃ clock : S → ℕ, ∀ a : Missing f, ∀ n ≤ H, clock (P^[n] (seed a.val)) = n := by
  let atAge (s : S) (i : ℕ) :=
    i ≤ H ∧ ∃ a : Missing f, P^[i] (seed a.val) = s
  let clock (s : S) := if h : ∃ i, atAge s i then Nat.find h else 0
  refine ⟨clock, fun a n hn => ?_⟩
  have h : ∃ i, atAge (P^[n] (seed a.val)) i := ⟨n,hn,a,rfl⟩
  simp only [clock, dite_eq_left h]
  obtain ⟨hj,b,e⟩ := Nat.find_spec h
  have le := Nat.find_min' h (show atAge (P^[n] (seed a.val)) n from ⟨hn,a,rfl⟩)
  exact le_antisymm le (le_of_not_gt fun lt =>
    b.property (collision f H P rev seed read ok _ _ _ _ hj hn e lt))

-- One decoder works forever when one autonomous device tracks every horizon.
theorem forever (P : S → S) (rev : Injective P) (seed : A → S) (read : S → A)
    (ok : ∀ h, tracks f h P seed read) :
    ∃ clock : S → ℕ, ∀ a : Missing f, ∀ n, clock (P^[n] (seed a.val)) = n := by
  let born (s : S) (n : ℕ) := ∃ a : Missing f, P^[n] (seed a.val) = s
  let clock (s : S) := if h : ∃ n, born s n then Nat.find h else 0
  refine ⟨clock, fun a n => ?_⟩
  have h : ∃ i, born (P^[n] (seed a.val)) i := ⟨n,a,rfl⟩
  simp only [clock, dite_eq_left h]
  obtain ⟨b,e⟩ := Nat.find_spec h
  have le := Nat.find_min' h (show born (P^[n] (seed a.val)) n from ⟨a,rfl⟩)
  exact le_antisymm le (le_of_not_gt fun lt =>
    b.property (collision f n P rev seed read (ok n) _ _ _ _ le le_rfl e lt))

-- A completed episode becomes a persistent target under a fixed selection rule.
variable {X G : Type}
def acquire (select : X → G) : X ⊕ G → X ⊕ G := Sum.elim (Sum.inr ∘ select) Sum.inr

theorem hold (select : X → G) (x : X) (n : ℕ) :
    (acquire select)^[n+1] (.inl x) = .inr (select x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih]; rfl

def episodeEquiv (select : X → G) : Missing (acquire select) ≃ X where
  toFun := fun a => match a with
    | ⟨.inl x,_⟩ => x
    | ⟨.inr y,h⟩ => False.elim (h ⟨.inr y,rfl⟩)
  invFun := fun x => ⟨.inl x, by rintro ⟨u,hu⟩; cases u <;> simp [acquire] at hu⟩
  left_inv := by
    rintro ⟨x,h⟩
    cases x with
    | inl x => rfl
    | inr y => exact False.elim (h ⟨.inr y,rfl⟩)
  right_inv := fun _ => rfl

theorem price [Fintype X] [Fintype G] (select : X → G) :
    Fintype.card (Bank (acquire select) H) =
      Fintype.card G + (H+1)*Fintype.card X := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_congr (episodeEquiv select), Fintype.card_sum]
  ring

-- At a single displayed goal, different episodes and ages are still disjoint.
theorem hidden (select : X → G) (P : S → S) (rev : Injective P)
    (seed : X ⊕ G → S) (read : S → X ⊕ G)
    (ok : tracks (acquire select) H P seed read) (y : G) :
    ∃ enc : Option ({x // select x = y} × Fin H) → S,
      Injective enc ∧ ∀ z, read (enc z) = .inr y := by
  let enc : Option ({x // select x = y} × Fin H) → S
    | none => P^[H] (seed (.inr y))
    | some (x,i) => P^[i.val+1] (seed (.inl x.val))
  have goal (n : ℕ) : (acquire select)^[n] (.inr y) = .inr y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih]; rfl
  have blank (x : X) : (.inl x : X ⊕ G) ∉ Set.range (acquire select) := by
    rintro ⟨u,hu⟩
    cases u <;> simp [acquire] at hu
  have zero (a) : read (seed a) = a := ok a 0 (Nat.zero_le _)
  have diff (x : X) (i : Fin H) :
      P^[i.val+1] (seed (.inl x)) ≠ P^[H] (seed (.inr y)) := by
    intro eq
    by_cases lt : i.val+1 < H
    · exact blank x (collision _ H P rev seed read ok _ _ _ _ (by omega) le_rfl eq lt)
    rw [show i.val+1 = H by omega] at eq
    have z := congrArg read (rev.iterate H eq)
    simp [zero] at z
  obtain ⟨clock,hc⟩ := age _ H P rev seed read ok
  refine ⟨enc,?_,?_⟩
  · rintro (_ | ⟨x,i⟩) (_ | ⟨u,j⟩) eq
    · rfl
    · exact (diff u j eq.symm).elim
    · exact (diff x i eq).elim
    · change P^[i.val+1] (seed (.inl x.val)) = P^[j.val+1] (seed (.inl u.val)) at eq
      have a := hc ⟨.inl x.val,blank x.val⟩ (i.val+1) (by omega)
      have b := hc ⟨.inl u.val,blank u.val⟩ (j.val+1) (by omega)
      have same : i = j := Fin.ext (Nat.succ.inj (a.symm.trans ((congrArg clock eq).trans b)))
      subst j
      have z := congrArg read (rev.iterate _ eq)
      rw [zero,zero] at z
      have xu : x = u := Subtype.ext (Sum.inl.inj z)
      rw [xu]
  · rintro (_ | ⟨x,i⟩)
    · exact (ok (.inr y) H le_rfl).trans (goal H)
    · exact (ok (.inl x.val) (i.val+1) (by omega)).trans
        ((hold select x.val i.val).trans (congrArg Sum.inr x.property))

-- A fresh actuator has one of two possible polarity settings.
def aim (episode : Bool × Bool) : Bool := episode.1 ^^ episode.2
def motor (goal polarity : Bool) : Bool := goal ^^ polarity

theorem remap (x y c : Bool) :
    motor (aim (x,y)) c ^^ c = aim (x,y) ∧
    motor (aim (x,y)) (!c) ≠ motor (aim (x,y)) c ∧
    aim (!x,y) ≠ aim (x,y) ∧ aim (!x,!y) = aim (x,y) := by
  cases x <;> cases y <;> cases c <;> decide

end
end DeepThought.GoalHold
