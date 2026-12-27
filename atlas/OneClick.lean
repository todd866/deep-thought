import Mathlib

/-! Exact state cost of one intervention at an arbitrary lap boundary.
A names distinct infinite passive readouts, not additional sensor ports.
S names the distinct experiments before the intervention is used. -/
namespace DeepThought.OneClick
open Function Finset
open scoped Classical
noncomputable section

structure Task (S A : Type) where
  next : Equiv.Perm S
  rotate : Equiv.Perm A
  base : S → A
  hit : S → A
  follows : ∀ s, base (next s) = rotate (base s)
  onto : Surjective base
  distinct : ∀ s t, base s = base t →
    (∀ n : ℕ, hit (next^[n] s) = hit (next^[n] t)) → s = t

structure Machine (S A Q : Type) where
  load : S → Q
  tick : Q → Q
  click : Q → Q
  view : Q → A

variable {S A Q : Type} {T : Task S A} {D : Machine S A Q}

-- Only legal experiments enter the specification. The post-click states
-- need never support a second intervention.
structure Works (T : Task S A) (D : Machine S A Q) : Prop where
  passive : ∀ s n, D.view (D.tick^[n] (D.load s)) = T.base (T.next^[n] s)
  active : ∀ s n j, D.view (D.tick^[j] (D.click (D.tick^[n] (D.load s)))) =
    T.rotate^[j] (T.hit (T.next^[n] s))

theorem load_injective (h : Works T D) : Injective D.load := by
  intro s t e
  apply T.distinct
  · have a := h.passive s 0
    rw [e] at a
    exact a.symm.trans (h.passive t 0)
  · intro n
    have a := h.active s n 0
    rw [e] at a
    exact a.symm.trans (h.active t n 0)

theorem passive_bound [Fintype Q] [Fintype S] (h : Works T D) :
    Fintype.card S ≤ Fintype.card Q := Fintype.card_le_of_injective _ (load_injective h)

theorem follow_iter (T : Task S A) (s : S) (n : ℕ) :
    T.base (T.next^[n] s) = T.rotate^[n] (T.base s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',T.follows,ih,iterate_succ_apply']

theorem cheap (T : Task S A) :
    ∃ D : Machine S A S, Works T D ∧ Bijective D.tick := by
  choose g hg using T.onto
  refine ⟨⟨id,T.next,g ∘ T.hit,T.base⟩,⟨fun _ _ => rfl,?_⟩,T.next.bijective⟩
  intro s n j
  exact (follow_iter T _ j).trans (congrArg (T.rotate^[j]) (hg _))

abbrev Row {X : Type} (f : X → A) (a : A) := {x : X // f x = a}
def count {X : Type} [Fintype X] (f : X → A) (a : A) := Fintype.card (Row f a)

variable [Fintype S] [Fintype A]

theorem row_total {X : Type} [Fintype X] (f : X → A) :
    ∑ a, count f a = Fintype.card X := by
  simpa only [Fintype.card_sigma,count] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)

omit [Fintype A] in
theorem transport_count (T : Task S A) (a : A) :
    count T.base a = count T.base (T.rotate a) := by
  let e : Row T.base a ≃ Row T.base (T.rotate a) :=
    { toFun := fun s => ⟨T.next s,by rw [T.follows,s.property]⟩
      invFun := fun s => ⟨T.next.symm s,by
        apply T.rotate.injective
        rw [← T.follows,T.next.apply_symm_apply,s.property]⟩
      left_inv := by intro x; ext; simp
      right_inv := by intro x; ext; simp }
  exact Fintype.card_congr e

def Reaches (T : Task S A) (a b : A) := ∃ n : ℕ, T.rotate^[n] a = b

omit [Fintype S] in
theorem rotation (T : Task S A) (a b : A) : Reaches T a (T.rotate b) ↔ Reaches T a b := by
  constructor
  · rintro ⟨n,h⟩
    have hpos := orderOf_pos T.rotate
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    refine ⟨t+n,?_⟩
    rw [iterate_add_apply,h,← iterate_succ_apply,← ht,← Equiv.Perm.coe_pow,pow_orderOf_eq_one]
    rfl
  · rintro ⟨n,rfl⟩
    exact ⟨n+1,iterate_succ_apply' _ _ _⟩

def demand (T : Task S A) (a : A) : ℕ :=
  univ.sup (fun b => if Reaches T b a then count T.hit b else 0)

def spare (T : Task S A) (a : A) := demand T a - count T.base a

def cost (T : Task S A) := ∑ a, max (count T.base a) (demand T a)

theorem constant_spare (T : Task S A) (a : A) : spare T a = spare T (T.rotate a) := by
  unfold spare
  rw [← transport_count T a]
  congr 1
  exact sup_congr rfl (fun b _ => by simp only [rotation T b a])

theorem required (T : Task S A) (a : A) :
    count T.hit a ≤ count T.base a + spare T a := by
  have e : Reaches T a a := ⟨0,rfl⟩
  have h : count T.hit a ≤ demand T a := by
    unfold demand
    simpa [e] using le_sup (f:=fun b => if Reaches T b a then count T.hit b else 0)
      (mem_univ a)
  unfold spare
  omega

omit [Fintype A] in
theorem count_le {X Y : Type} [Fintype X] [Fintype Y] {u : X → A} {v : Y → A}
    {f : X → Y} (inj : Injective f) (a b : A) (h : ∀ x, u x = a → v (f x) = b) :
    count u a ≤ count v b := by
  let g : Row u a → Row v b := fun x => ⟨f x,h x x.property⟩
  exact Fintype.card_le_of_injective g (fun _ _ eq => Subtype.ext
    (inj (congrArg (fun x : Row v b => x.val) eq)))

theorem lower [Fintype Q] (h : Works T D) (step : Injective D.tick)
    (click : Injective D.click) : cost T ≤ Fintype.card Q := by
  rw [← row_total D.view]
  refine sum_le_sum (fun a _ => max_le ?_ ?_)
  · apply count_le (load_injective h)
    intro s e
    exact (h.passive s 0).trans e
  · apply Finset.sup_le
    intro b _
    split
    · next e =>
      obtain ⟨n,hn⟩ := e
      apply count_le ((step.iterate n).comp (click.comp (load_injective h)))
      intro s eq
      exact (h.active s 0 n).trans ((congrArg (T.rotate^[n]) eq).trans hn)
    · exact Nat.zero_le _


abbrev Extra (T : Task S A) := Σ a, Fin (spare T a)
abbrev Store (T : Task S A) := S ⊕ Extra T

def view (T : Task S A) : Store T → A := Sum.elim T.base Sigma.fst

def drift (T : Task S A) : Equiv.Perm (Extra T) :=
  Equiv.sigmaCongr T.rotate (fun a => finCongr (constant_spare T a))

def advance (T : Task S A) : Equiv.Perm (Store T) := Equiv.sumCongr T.next (drift T)

theorem reading (T : Task S A) (q : Store T) :
    view T (advance T q) = T.rotate (view T q) := by
  cases q with
  | inl s => exact T.follows s
  | inr x => rfl

theorem readings (T : Task S A) (q : Store T) (n : ℕ) :
    view T ((advance T)^[n] q) = T.rotate^[n] (view T q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',reading,ih,iterate_succ_apply']

theorem loading (T : Task S A) (s : S) (n : ℕ) :
    (advance T)^[n] (Sum.inl s) = Sum.inl (T.next^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; rfl

theorem size (T : Task S A) : Fintype.card (Store T) = cost T := by
  rw [Fintype.card_sum,← row_total T.base,Fintype.card_sigma]
  simp only [Fintype.card_fin,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  unfold spare
  omega

theorem room (T : Task S A) (a : A) : count T.hit a ≤ count (view T) a := by
  let slot : Row T.base a ⊕ Fin (spare T a) → Row (view T) a
    | .inl x => ⟨.inl x.val,x.property⟩
    | .inr j => ⟨.inr ⟨a,j⟩,rfl⟩
  have inj : Injective slot := by
    intro x y
    cases x <;> cases y <;> simp [slot,Subtype.ext_iff]
  apply (required T a).trans
  simpa only [Fintype.card_sum,Fintype.card_fin,count] using Fintype.card_le_of_injective slot inj

-- Assign distinct destinations inside each required passive future.
theorem allocate (T : Task S A) :
    ∃ f : S → Store T, Injective f ∧ ∀ s, view T (f s) = T.hit s := by
  let e (a : A) : Row T.hit a ↪ Row (view T) a :=
    (Embedding.nonempty_of_card_le (room T a)).some
  let f := fun s => (e (T.hit s) ⟨s,rfl⟩).val
  have eq (s : S) : view T (f s) = T.hit s := (e _ _).property
  refine ⟨f,?_,eq⟩
  intro x y h
  have hy : T.hit x = T.hit y := (eq x).symm.trans ((congrArg (view T) h).trans (eq y))
  have agree (a : A) (s : S) (hs : T.hit s = a) : (e a ⟨s,hs⟩).val = f s := by
    subst a; rfl
  have z : (e (T.hit y) ⟨x,hy⟩).val = (e (T.hit y) ⟨y,rfl⟩).val :=
    (agree _ x hy).trans h
  exact congrArg (fun t : Row T.hit (T.hit y) => t.val)
    ((e _).injective (Subtype.ext z))

-- The specification is silent after a second click. Complete the injection
-- to a permutation without using any further states.
theorem switch (T : Task S A) :
    ∃ g : Equiv.Perm (Store T), ∀ s, view T (g (.inl s)) = T.hit s := by
  obtain ⟨f,hf,matchAt⟩ := allocate T
  let i : S → Store T := Sum.inl
  have hi : Injective i := Sum.inl_injective
  let e := (Equiv.ofInjective i hi).symm.trans (Equiv.ofInjective f hf)
  refine ⟨e.extendSubtype,fun s => ?_⟩
  have mem : i s ∈ Set.range i := ⟨s,rfl⟩
  change view T (e.extendSubtype (i s)) = _
  rw [Equiv.extendSubtype_apply_of_mem e (i s) mem]
  change view T ((Equiv.ofInjective f hf)
    ((Equiv.ofInjective i hi).symm ((Equiv.ofInjective i hi) s))).val = _
  rw [Equiv.symm_apply_apply]
  exact matchAt s

theorem sharp (T : Task S A) :
    ∃ D : Machine S A (Store T), Works T D ∧ Bijective D.tick ∧ Bijective D.click ∧
      Fintype.card (Store T) = cost T := by
  obtain ⟨g,desired⟩ := switch T
  refine ⟨⟨Sum.inl,advance T,g,view T⟩,⟨?_,?_⟩,(advance T).bijective,g.bijective,size T⟩
  · intro s n
    change view T ((advance T)^[n] (.inl s)) = _
    rw [loading]; rfl
  · intro s n j
    change view T ((advance T)^[j] (g ((advance T)^[n] (.inl s)))) = _
    rw [loading,readings,desired]

end
end DeepThought.OneClick
