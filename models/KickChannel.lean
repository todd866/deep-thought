import KickImage
import ReaderDecision

/-! At most one physical change to a single second cell, either before
the run or after it. The observer receives the complete terminal state. -/
namespace DeepThought.KickChannel
open Function KickFlow KickImage
variable {n : ℕ} {A : Type*}

def Near (x y : Pair n) :=
  x = y ∨ (x.1 = y.1 ∧ ∃ i, ∀ j, j ≠ i → x.2 j = y.2 j)

def Can (e : Pair n → Pair n) (x z : Pair n) :=
  (∃ y, Near x y ∧ z = e y) ∨ Near (e x) z

def Protected (e : Pair n → Pair n) (label : Pair n → A) :=
  ∃ judge : Pair n → A, ∀ x z, Can e x z → judge z = label x

def ByFirst (label : Pair n → A) :=
  ∀ x y, x.1 = y.1 → label x = label y

theorem spread (label : Pair n → A) (h : ∀ x y, Near x y → label x = label y) :
    ByFirst label := by
  rintro ⟨u,v⟩ ⟨w,z⟩ (e : u = w)
  subst w
  exact ReaderDecision.connected (fun r => label (u,r))
    (fun a b i ha => h _ _ (.inr ⟨rfl,i,ha⟩)) v z

theorem same (label : Pair n → A) (h : ByFirst label) (x y : Pair n) (e : Near x y) :
    label x = label y :=
  h x y (e.elim (fun a => congrArg Prod.fst a) And.left)

theorem two_views (e : Equiv.Perm (Pair n)) (label : Pair n → A) :
    Protected e label ↔ ByFirst label ∧ ByFirst (label ∘ e.symm) := by
  constructor
  · rintro ⟨j,h⟩
    have clean (x : Pair n) : j (e x) = label x := h _ _ (.inr (.inl rfl))
    have undo (z : Pair n) : j z = label (e.symm z) := by
      simpa using clean (e.symm z)
    constructor
    · exact spread _ fun x y xy => (h x (e y) (.inl ⟨y,xy,rfl⟩)).symm.trans (clean y)
    · apply spread
      intro x y xy
      have he := h (e.symm x) y (.inr (by rwa [e.apply_symm_apply]))
      exact he.symm.trans (undo y)
  · rintro ⟨a,b⟩
    refine ⟨label ∘ e.symm,fun x z possible => ?_⟩
    rcases possible with ⟨y,xy,rfl⟩ | late
    · simpa using (same _ a x y xy).symm
    · simpa using (same _ b (e x) z late).symm

theorem classify (d : Equiv.Perm (Fin n)) (t : ℕ) (label : Pair n → A) :
    Protected (run d t) label ↔
      ∀ x y, x.1 + y.1 ∈ Set.range (response d t) → label x = label y := by
  let e := Equiv.ofBijective (run d t) (invertible d t)
  rw [show run d t = ⇑e from rfl,two_views]
  constructor
  · rintro ⟨a,b⟩ x y h
    have h' := (cylinder d t (x+y)).mpr h
    rw [linear,Prod.fst_add] at h'
    obtain ⟨v,hv⟩ := h'
    have eq : (e (x+(0,v))).1 = (e y).1 := by
      change (run d t (x+(0,v))).1 = _
      rw [linear,Prod.fst_add,← response,hv,← add_assoc,twice,zero_add]
      rfl
    refine (a x (x+(0,v)) (by simp)).trans ?_
    simpa using b _ _ eq
  · intro h
    constructor
    · intro x y eq
      apply h
      rw [eq,twice]
      exact ⟨0,zero d t⟩
    · intro x y eq
      apply h
      apply (cylinder d t (e.symm x + e.symm y)).mp
      rw [linear]
      change (e (e.symm x) + e (e.symm y)).1 ∈ _
      rw [e.apply_symm_apply,e.apply_symm_apply,Prod.fst_add,eq,twice]
      exact ⟨0,zero d t⟩

end DeepThought.KickChannel
