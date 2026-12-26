import Mathlib

namespace DeepThought.ReturnPhase
noncomputable section
variable {X C : Type} [AddCommGroup C]

/-- Reachability by a reversible excursion with additive net change.
No trajectory, duration, move count or generator is distinguished. -/
structure Paths (X C : Type) [AddCommGroup C] where
  rel : X → X → C → Prop
  stay : ∀ x, rel x x 0
  back : ∀ {x y a}, rel x y a → rel y x (-a)
  chain : ∀ {x y z a b}, rel x y a → rel y z b → rel x z (a + b)

variable (P : Paths X C) (o : X)

def loops : AddSubgroup C where
  carrier := {a | P.rel o o a}
  zero_mem' := P.stay o
  add_mem' := P.chain
  neg_mem' := P.back

abbrev Reach := {z : X × C // P.rel o z.1 z.2}

theorem coset {x : X} {a : C} (ha : P.rel o x a) (b : C) :
    P.rel o x b ↔ b - a ∈ loops P o := by
  constructor
  · intro hb
    rw [sub_eq_add_neg]
    exact P.chain hb (P.back ha)
  · intro h
    simpa using P.chain (show P.rel o o (b - a) from h) ha

/- Any one reference excursion per reachable endpoint is enough.
The cardinal result is independent of these choices. -/
variable (s : X → C) (hs : ∀ x, P.rel o x (s x))

def split (w : ∀ x, P.rel o x (s x)) : Reach P o ≃ X × loops P o where
  toFun z := (z.val.1, ⟨z.val.2 - s z.val.1, (coset P o (w _) _).mp z.property⟩)
  invFun z := ⟨(z.1,z.2.val + s z.1),P.chain (show P.rel o o z.2.val from z.2.property) (w z.1)⟩
  left_inv := by intro z; ext <;> simp
  right_inv := by intro z; ext <;> simp

include hs in
theorem read_iff :
    (∃ read : X → C, ∀ x a, P.rel o x a → read x = a) ↔
    ∀ a, P.rel o o a → a = 0 := by
  constructor
  · rintro ⟨read,h⟩ a ha
    exact (h o a ha).symm.trans (h o 0 (P.stay o))
  · intro h
    refine ⟨s,fun x a ha => ?_⟩
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h _ (P.chain (hs x) (P.back ha)))

/-- A path segment transports the unresolved offset bijectively. -/
def transport (w : ∀ x, P.rel o x (s x)) {x y : X} {a : C} (edge : P.rel x y a) :
    Equiv.Perm (loops P o) :=
  Equiv.addRight (⟨s x + a - s y,(coset P o (w y) _).mp (P.chain (w x) edge)⟩ : loops P o)

theorem update (w : ∀ x, P.rel o x (s x)) {x y : X} {a : C} (edge : P.rel x y a)
    (h : loops P o) :
    (transport P o s w edge h).val + s y = h.val + s x + a := by
  change h.val + (s x + a - s y) + s y = _
  abel

include hs in
theorem cost [Fintype X] [Fintype (loops P o)] {M : Type} [Fintype M]
    (decode : M → X × C) (cover : ∀ x a, P.rel o x a → ∃ m, decode m = (x,a)) :
    Fintype.card X * Fintype.card (loops P o) ≤ Fintype.card M := by
  let e := (split P o s hs).symm
  have rep : ∀ z, ∃ m, decode m = (e z).val := fun z => cover _ _ (e z).property
  choose f hf using rep
  have inj : Function.Injective f := by
    intro i j eq
    apply e.injective
    exact Subtype.ext ((hf i).symm.trans ((congrArg decode eq).trans (hf j)))
  simpa using Fintype.card_le_of_injective f inj

/- Even a nonlinear readout of net phase must identify exactly those
differences carried by loops, or possibly more. -/
include hs in
theorem observable {Y : Type} (f : C → Y) :
    (∃ read : X → Y, ∀ x a, P.rel o x a → read x = f a) ↔
    ∀ x a b, P.rel o x a → b - a ∈ loops P o → f a = f b := by
  constructor
  · rintro ⟨read,r⟩ x a b ha h
    exact (r x a ha).symm.trans (r x b ((coset P o ha b).mpr h))
  · intro h
    exact ⟨fun x => f (s x),fun x a ha => h x _ _ (hs x) ((coset P o (hs x) a).mp ha)⟩

include hs in
theorem quotient_read :
    ∃ read : X → C ⧸ loops P o, ∀ x a, P.rel o x a →
      read x = QuotientAddGroup.mk a := by
  refine (observable P o s hs (fun a => (QuotientAddGroup.mk a : C ⧸ loops P o))).mpr ?_
  intro x a b _ h
  apply Eq.symm
  apply sub_eq_zero.mp
  exact (QuotientAddGroup.eq_zero_iff (b - a)).mpr h

theorem unbounded (R : Paths X ℤ) {a : ℤ} (loop : R.rel o o a) (nonzero : a ≠ 0)
    {M : Type} [Finite M] (read : M → ℤ)
    (cover : ∀ b, R.rel o o b → ∃ m, read m = b) : False := by
  have h : ∀ n : ℕ, ∃ m, read m = (n : ℤ) * a := by
    intro n
    apply cover
    have k := (loops R o).nsmul_mem (show a ∈ loops R o from loop) n
    rw [nsmul_eq_mul] at k
    exact k
  choose f hf using h
  have inj : Function.Injective f := by
    intro i j e
    have eq := (hf i).symm.trans ((congrArg read e).trans (hf j))
    exact_mod_cast mul_right_cancel₀ nonzero eq
  have : Finite ℕ := Finite.of_injective f inj
  exact not_finite ℕ

end
end DeepThought.ReturnPhase
