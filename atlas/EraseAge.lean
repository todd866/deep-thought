import GoalHold

/-! At the exact reversible storage bound, one extra sample from every
preparation determines the complete machine up to renaming its states. -/
namespace DeepThought.EraseAge
open Function DeepThought.GoalHold
open scoped Classical
noncomputable section

variable {A S T : Type} [Fintype A] [Fintype S] [Fintype T] {f : A → A} {H : ℕ}

structure Exact (f : A → A) (H : ℕ) (S : Type) [Fintype S] where
  step : S → S
  rev : Injective step
  seed : A → S
  read : S → A
  run : tracks f H step seed read
  size : Fintype.card S = Fintype.card A + Fintype.card (Missing f) * H

variable (D : Exact f H S)

theorem seed_read (x : A) : D.read (D.seed x) = x := D.run x 0 (Nat.zero_le _)

theorem cover : Surjective (pack f H D.step D.seed) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨packing f H D.step D.rev D.seed D.read D.run,by simp [Bank,D.size]⟩).2

def probe (x : A) := D.read (D.step^[H+1] (D.seed x))

-- If the next reading has a predecessor, take the ordinary edge.
-- Otherwise use the observed missing label to close a private chain.
def route (x : A) := if probe D x ∈ Set.range f then f x else probe D x

theorem exits (pos : 0 < H) (x : A) :
    D.step (D.seed x) = D.seed (f x) ∨
      ∃ y : Missing f, D.step^[H+1] (D.seed x) = D.seed y.val := by
  obtain ⟨q,eq⟩ := cover D (D.step^[H+1] (D.seed x))
  rcases q with y | ⟨y,i⟩
  · change D.step^[H] (D.seed y) = _ at eq
    rw [iterate_succ_apply] at eq
    have e := D.rev.iterate H eq
    have r := D.run x 1 pos
    rw [iterate_one,iterate_one,← e,seed_read] at r
    exact Or.inl (e.symm.trans (congrArg D.seed r))
  · change D.step^[i.val] (D.seed y.val) = _ at eq
    by_cases z : i.val = 0
    · rw [z,iterate_zero_apply] at eq
      exact Or.inr ⟨y,eq.symm⟩
    have hi := i.isLt
    rw [show i.val = (i.val-1)+1 by omega,iterate_succ_apply',iterate_succ_apply'] at eq
    exact (y.property (collision f H D.step D.rev D.seed D.read D.run _ _ _ _
      (by omega) le_rfl (D.rev eq) (by omega))).elim

theorem in_image (pos : 0 < H) (x : A) (a : D.step (D.seed x) = D.seed (f x)) :
    probe D x ∈ Set.range f := by
  have e : probe D x = f^[H] (f x) := by
    unfold probe
    rw [iterate_succ_apply,a,D.run _ H le_rfl]
  rw [e,show H = H-1+1 by omega,iterate_succ_apply']
  exact ⟨_,rfl⟩

theorem direct (pos : 0 < H) (x : A) (h : route D x ∈ Set.range f) :
    D.step (D.seed x) = D.seed (route D x) ∧ route D x = f x := by
  rcases exits D pos x with a | ⟨y,b⟩
  · simp only [route,ite_eq_left (in_image D pos x a),a,and_self]
  · have e : probe D x = y.val := by unfold probe; rw [b,seed_read]
    simp only [route,e,ite_eq_right y.property] at h
    exact (y.property h).elim

theorem delayed (pos : 0 < H) (x : A) (h : route D x ∉ Set.range f) :
    D.step^[H+1] (D.seed x) = D.seed (route D x) := by
  have m : probe D x ∉ Set.range f := by
    intro m
    exact h (by rw [route,ite_eq_left m]; exact ⟨x,rfl⟩)
  rw [route,ite_eq_right m]
  rcases exits D pos x with a | ⟨y,b⟩
  · exact (m (in_image D pos x a)).elim
  · unfold probe
    rw [b,seed_read]

theorem permutation (pos : 0 < H) : Bijective (route D) := by
  have factor (x : A) : D.step^[H+1] (D.seed x) =
      if route D x ∈ Set.range f then D.step^[H] (D.seed (route D x))
      else D.seed (route D x) := by
    split
    · rename_i h; rw [iterate_succ_apply,(direct D pos x h).1]
    · exact delayed D pos x (by assumption)
  apply Finite.injective_iff_bijective.mp
  intro x y e
  have q : D.step^[H+1] (D.seed x) = D.step^[H+1] (D.seed y) := by
    rw [factor x,factor y,e]
  simpa only [seed_read] using congrArg D.read (D.rev.iterate _ q)

def routingPerm (pos : 0 < H) := Equiv.ofBijective (route D) (permutation D pos)

-- Every omitted reading returns from one and only one starting label.
theorem return_iff (pos : 0 < H) (x : A) (y : Missing f) :
    probe D x = y.val ↔ route D x = y.val := by
  constructor
  · intro e; simp only [route,e,ite_eq_right y.property]
  · intro e
    have m : route D x ∉ Set.range f := e.symm ▸ y.property
    unfold probe
    rw [delayed D pos x m,seed_read,e]

theorem exactly_once (pos : 0 < H) (y : Missing f) :
    ∃! x, probe D x = y.val := by
  obtain ⟨x,h⟩ := (permutation D pos).2 y.val
  exact ⟨x,(return_iff D pos x y).mpr h,fun z ez =>
    (permutation D pos).1 (((return_iff D pos z y).mp ez).trans h.symm)⟩

theorem error_iff (pos : 0 < H) (x : A) :
    probe D x ≠ f^[H+1] x ↔ probe D x ∉ Set.range f := by
  constructor
  · intro bad h
    have m : route D x ∈ Set.range f := by rw [route,ite_eq_left h]; exact ⟨x,rfl⟩
    obtain ⟨a,b⟩ := direct D pos x m
    apply (bad _).elim
    unfold probe
    rw [iterate_succ_apply,a,b,D.run _ H le_rfl,iterate_succ_apply]
  · intro miss e
    apply miss
    rw [e,iterate_succ_apply']
    exact ⟨_,rfl⟩

-- The route is a permutation on visible labels. Its edges take either
-- one step or H+1 steps between prepared states.
def realise (g : Equiv.Perm A) : Bank f H → S
  | .inl x => D.seed x
  | .inr (y,i) => D.step^[i.val+1] (D.seed (g.symm y.val))

theorem readback (g : Equiv.Perm A) (s : Bank f H) :
    D.read (realise D g s) = display f H g s := by
  rcases s with x | ⟨y,i⟩
  · exact seed_read D x
  · exact D.run _ _ i.isLt

theorem advance (pos : 0 < H) (g : Equiv.Perm A) (hg : ∀ x, g x = route D x)
    (s : Bank f H) :
    realise D g (GoalHold.next f H g s) = D.step (realise D g s) := by
  rcases s with x | ⟨y,i⟩
  · by_cases m : g x ∈ Set.range f
    · have a := (direct D pos x (hg x ▸ m)).1
      rw [← hg] at a
      simp [GoalHold.next,m,realise,a]
    · simp [GoalHold.next,m,pos,realise]
  · by_cases lt : i.val+1 < H
    · simp only [GoalHold.next,dite_eq_left lt,realise,iterate_succ_apply' D.step (i.val+1)]
    · have e : route D (g.symm y.val) = y.val := (hg _).symm.trans (g.apply_symm_apply _)
      have m : route D (g.symm y.val) ∉ Set.range f := by rw [e]; exact y.property
      have a := delayed D pos _ m
      rw [e] at a
      have hi := i.isLt
      simp only [GoalHold.next,dite_eq_right lt,realise]
      rw [show i.val + 1 = H by omega, ← iterate_succ_apply' D.step H, a]

theorem normal_form (pos : 0 < H) (g : Equiv.Perm A) (hg : ∀ x, g x = route D x) :
    ∃ e : Bank f H ≃ S, (∀ x, e (.inl x) = D.seed x) ∧
      (∀ s, D.read (e s) = display f H g s) ∧
      (∀ s, e (GoalHold.next f H g s) = D.step (e s)) := by
  have path (x : A) (n : ℕ) : realise D g ((GoalHold.next f H g)^[n] (.inl x)) =
      D.step^[n] (D.seed x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',advance D pos g hg,ih,iterate_succ_apply']
  have sur : Surjective (realise D g) := by
    intro s
    obtain ⟨z,rfl⟩ := cover D s
    exact ⟨_,path (entry f H z) (depth f H z)⟩
  have bij := (Fintype.bijective_iff_surjective_and_card (realise D g)).mpr
    ⟨sur,by simp [Bank,D.size]⟩
  exact ⟨Equiv.ofBijective _ bij,fun _ => rfl,readback D g,advance D pos g hg⟩

theorem identifies (E : Exact f H T) (pos : 0 < H) (agree : ∀ x, probe D x = probe E x) :
    ∃ e : S ≃ T, (∀ x, e (D.seed x) = E.seed x) ∧ (∀ s, E.read (e s) = D.read s) ∧
      (∀ s, e (D.step s) = E.step (e s)) := by
  let g := routingPerm D pos
  have same (x) : g x = route E x := by
    change route D x = _
    unfold route
    rw [agree]
  obtain ⟨d,ds,dr,dt⟩ := normal_form D pos g (fun _ => rfl)
  obtain ⟨b,bs,br,bt⟩ := normal_form E pos g same
  refine ⟨d.symm.trans b,?_,?_,?_⟩
  · intro x
    rw [Equiv.trans_apply,← ds,d.symm_apply_apply,bs]
  · intro s
    obtain ⟨z,rfl⟩ := d.surjective s
    rw [Equiv.trans_apply,d.symm_apply_apply,br,dr]
  · intro s
    obtain ⟨z,rfl⟩ := d.surjective s
    rw [Equiv.trans_apply,Equiv.trans_apply,d.symm_apply_apply,← dt,d.symm_apply_apply,bt]

-- Conversely, all permitted routings are attained.
def make (f : A → A) (H : ℕ) (g : Equiv.Perm A)
    (h : ∀ x, g x ∈ Set.range f → f x = g x) : Exact f H (Bank f H) where
  step := GoalHold.next f H g
  rev := (backwards f H g).injective
  seed := Sum.inl
  read := display f H g
  run := works f H g h
  size := by simp [Bank]

theorem recover (pos : 0 < H) (g : Equiv.Perm A)
    (h : ∀ x, g x ∈ Set.range f → f x = g x) :
    route (make f H g h) = g := by
  funext x
  by_cases m : g x ∈ Set.range f
  · have a : (make f H g h).step ((make f H g h).seed x) =
        (make f H g h).seed (f x) := by
      simp [make,GoalHold.next,m,h x m]
    rw [route,ite_eq_left (in_image _ pos x a),h x m]
  · apply (return_iff _ pos x ⟨g x,m⟩).mp
    change display f H g ((GoalHold.next f H g)^[H+1] (.inl x)) = g x
    have e := chain f H g x m (H-1) (by omega)
    rw [show H - 1 + 1 = H by omega] at e
    rw [iterate_succ_apply',e]
    simp [GoalHold.next,display,show ¬ (H - 1 + 1 < H) by omega]

variable {z : A}

theorem reset_read (R : Exact (fun _ => z) H S) :
    probe R = route R := by
  funext x
  unfold route
  split
  · rename_i m
    obtain ⟨_,e⟩ := m
    exact e.symm
  · rfl

theorem reset_permutation (R : Exact (fun _ => z) H S) (pos : 0 < H) :
    Bijective (probe R) := by
  rw [reset_read]
  exact permutation R pos

theorem any_permutation (z : A) (pos : 0 < H) (g : Equiv.Perm A) :
    ∃ R : Exact (fun _ => z) H (Bank (fun _ => z) H), probe R = g := by
  have h (x : A) (m : g x ∈ Set.range (fun _ : A => z)) : z = g x := by
    obtain ⟨_,e⟩ := m
    exact e
  refine ⟨make (fun _ => z) H g h,?_⟩
  rw [reset_read,recover pos]


-- At any binary horizon, one additional state lets two devices agree
-- through the extra sample and disagree on both inputs one step later.
-- Use the same range membership decision as the polymorphic construction.
local instance : DecidableEq Bool := fun _ _ => Classical.propDecidable _

abbrev blank : Bool → Bool := fun _ => false

theorem binary_size (n : ℕ) : Fintype.card (Bank blank n) = n + 2 := by
  let e : Missing blank ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨true,by simp⟩
      left_inv := by
        rintro ⟨x,hx⟩
        cases x
        · exact (hx ⟨true,rfl⟩).elim
        · rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_congr e]
  simp [Nat.add_comm]

theorem one_spare (n : ℕ) :
    ∃ R Q : Exact blank (n+1) (Bank blank (n+1)),
      Fintype.card (Bank blank (n+1)) = Fintype.card (Bank blank n) + 1 ∧
      (∀ x i, i ≤ n+1 → R.read (R.step^[i] (R.seed x)) = Q.read (Q.step^[i] (Q.seed x))) ∧
      (∀ x, probe R x ≠ probe Q x) := by
  obtain ⟨R,hR⟩ := any_permutation false (Nat.succ_pos n) (Equiv.refl Bool)
  obtain ⟨Q,hQ⟩ := any_permutation false (Nat.succ_pos n) (Equiv.swap false true)
  refine ⟨R,Q,?_,fun x i hi => (R.run x i hi).trans (Q.run x i hi).symm,?_⟩
  · rw [binary_size,binary_size]
  · intro x; rw [hR,hQ]; cases x <;> simp

end
end DeepThought.EraseAge
