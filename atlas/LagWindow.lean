import Mathlib
namespace DeepThought.LagWindow

abbrev Word (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def advance (F : Word (n+1) → Bool) (x : Word (n+1)) : Word (n+1) :=
  Fin.snoc (Fin.tail x) (F x)

def rule (g : Word n → Bool) (x : Word (n+1)) := x 0 ^^ g (Fin.tail x)

theorem shift (F : Word (n+1) → Bool) (x : Word (n+1)) (i : Fin n) :
    advance F x i.castSucc = x i.succ := by simp [advance,Fin.tail]

theorem last (F : Word (n+1) → Bool) (x : Word (n+1)) :
    advance F x (Fin.last n) = F x := by simp [advance]

theorem window (F : Word (n+1) → Bool) (x : Word (n+1)) (i : Fin (n+1)) :
    ((advance F)^[i.val] x) 0 = x i := by
  suffices h : ∀ k : ℕ, ∀ j : Fin (n+1), ∀ u : Fin (n+1), j.val + k = u.val →
      ((advance F)^[k] x) j = x u from h i.val 0 i (by simp)
  intro k
  induction k with
  | zero =>
    intro j u e
    have eq : j = u := Fin.ext (by omega)
    simp [eq]
  | succ k ih =>
    intro j u e
    let l : Fin n := ⟨j.val,by omega⟩
    have eq : j = l.castSucc := Fin.ext rfl
    rw [Function.iterate_succ_apply',eq,shift]
    exact ih l.succ u (by simp [l]; omega)

theorem nextBit (F : Word (n+1) → Bool) (x : Word (n+1)) :
    ((advance F)^[n+1] x) 0 = F x := by
  rw [Function.iterate_succ_apply]
  exact (window F (advance F x) (Fin.last n)).trans (last F x)

theorem reversible (g : Word n → Bool) : Function.Bijective (advance (rule g)) := by
  apply Finite.injective_iff_bijective.mp
  intro x y e
  have tails : Fin.tail x = Fin.tail y := by
    funext i
    simpa only [shift,Fin.tail] using congrFun e i.castSucc
  have h := congrFun e (Fin.last n)
  rw [last,last,rule,rule,tails] at h
  have heads : x 0 = y 0 := by
    cases t : g (Fin.tail y) <;> simp [t] at h <;> exact h
  funext i
  refine Fin.cases heads (fun j => ?_) i
  exact congrFun tails j

theorem classify (F : Word (n+1) → Bool) (inj : Function.Injective (advance F)) :
    ∃ g, F = rule g := by
  let g := fun t : Word n => F (Fin.cons false t)
  refine ⟨g,?_⟩
  funext x
  let y : Word (n+1) := Fin.cons false (Fin.tail x)
  have tails : Fin.tail y = Fin.tail x := by simp [y]
  have head : y 0 = false := by simp [y]
  change F x = (x 0 ^^ F y)
  cases h : x 0 with
  | false =>
    have eq : x = y := by
      funext i
      exact Fin.cases (h.trans head.symm) (fun j => congrFun tails.symm j) i
    simp [eq]
  | true =>
    have ne : F x ≠ F y := by
      intro a
      have z : advance F x = advance F y := by unfold advance; rw [tails,a]
      have u := congrFun (inj z) 0
      simp [h,head] at u
    cases a : F x <;> cases b : F y <;> simp_all

theorem distinct : Function.Injective (rule (n := n)) := by
  intro g h e
  funext t
  simpa [rule] using congrFun e (Fin.cons false t : Word (n+1))

theorem count (n : ℕ) :
    Fintype.card {F : Word (n+1) → Bool // Function.Bijective (advance F)} = 2^(2^n) := by
  classical
  let f : (Word n → Bool) → {F : Word (n+1) → Bool // Function.Bijective (advance F)} :=
    fun g => ⟨rule g,reversible g⟩
  have b : Function.Bijective f := by
    constructor
    · exact fun _ _ e => distinct (congrArg Subtype.val e)
    · intro F
      obtain ⟨g,e⟩ := classify F.val F.property.1
      exact ⟨g,Subtype.ext e.symm⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f b)]
  simp [Word]

def trace {X : Type} (L : ℕ) (T : X → X) (r : X → Bool) (x : X) : Word L :=
  fun i => r (T^[i.val] x)

theorem exactRecord (g : Word n → Bool) :
    trace (n+1) (advance (rule g)) (fun x => x 0) = id := by
  funext x i
  exact window _ _ _

theorem opposite (g : Word n → Bool) (x : Word (n+1)) :
    ((advance (rule (fun t => !g t)))^[n+1] x) 0 =
      !(((advance (rule g))^[n+1] x) 0) := by
  rw [nextBit,nextBit,rule,rule]
  cases x 0 <;> cases g (Fin.tail x) <;> rfl

theorem lower {X : Type} [Fintype X] (T : X → X) (r : X → Bool)
    (allWords : Function.Surjective (trace (n+1) T r)) : 2^(n+1) ≤ Fintype.card X := by
  simpa [Word] using Fintype.card_le_of_surjective _ allWords

theorem conjugate {X : Type} [Fintype X] (T : X → X) (r : X → Bool)
    (rev : Function.Injective T) (allWords : Function.Surjective (trace (n+1) T r))
    (size : Fintype.card X = 2^(n+1)) :
    Function.Bijective (trace (n+1) T r) ∧
    ∃! g : Word n → Bool, ∀ x,
      trace (n+1) T r (T x) = advance (rule g) (trace (n+1) T r x) := by
  have b := (Fintype.bijective_iff_surjective_and_card (trace (n+1) T r)).mpr
    ⟨allWords,by simp [Word,size]⟩
  let e := Equiv.ofBijective _ b
  let F := fun w => r (T^[n+1] (e.symm w))
  have move (x : X) : e (T x) = advance F (e x) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [last]
      unfold F
      rw [Equiv.symm_apply_apply,Function.iterate_succ_apply]
      rfl
    · rw [shift]
      change r (T^[j.val] (T x)) = r (T^[j.val+1] x)
      rw [Function.iterate_succ_apply]
  have inj : Function.Injective (advance F) := by
    intro u v
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    rw [← move,← move]
    exact fun a => congrArg e (rev (e.injective a))
  obtain ⟨g,w⟩ := classify F inj
  refine ⟨b,g,fun x => by rw [← w]; exact move x,?_⟩
  intro g' hg
  apply distinct
  funext u
  obtain ⟨x,rfl⟩ := e.surjective u
  have z : advance (rule g') (e x) = advance F (e x) := (hg x).symm.trans (move x)
  rw [w] at z
  simpa only [last] using congrFun z (Fin.last n)

-- For identification, the final n bits of the training records are decisive.
def Identifies (S : Finset (Word (n+1))) :=
  ∀ g h : Word n → Bool, (∀ x ∈ S, rule g x = rule h x) → g = h

theorem coverage (S : Finset (Word (n+1))) :
    Identifies S ↔ ∀ t : Word n, ∃ x ∈ S, Fin.tail x = t := by
  constructor
  · intro ident t
    by_contra! bad
    let g := fun _ : Word n => false
    let h := fun u : Word n => decide (u = t)
    have e := ident g h (fun x hx => by simp [rule,g,h,bad x hx])
    have z := congrFun e t
    simp [g,h] at z
  · intro allT g h agree
    funext t
    obtain ⟨x,hx,rfl⟩ := allT t
    have z := agree x hx
    unfold rule at z
    cases e : x 0 <;> simp [e] at z <;> exact z

theorem sampleBound (S : Finset (Word (n+1))) (h : Identifies S) :
    2^n ≤ S.card := by
  have e : S.image Fin.tail = Finset.univ :=
    Finset.eq_univ_of_forall (fun t => Finset.mem_image.mpr ((coverage S).mp h t))
  have z := Finset.card_image_le (s := S) (f := Fin.tail)
  rw [e] at z
  simpa [Word] using z

theorem sufficient (n : ℕ) : ∃ S : Finset (Word (n+1)), Identifies S ∧ S.card = 2^n := by
  let f := fun t : Word n => (Fin.cons false t : Word (n+1))
  refine ⟨Finset.univ.image f,(coverage _).mpr ?_,?_⟩
  · intro t
    exact ⟨f t,Finset.mem_image_of_mem f (Finset.mem_univ _),by simp [f]⟩
  · have inj : Function.Injective f := by
      intro x y e
      simpa [f] using congrArg Fin.tail e
    rw [Finset.card_image_of_injective _ inj]
    simp [Word]
end DeepThought.LagWindow
