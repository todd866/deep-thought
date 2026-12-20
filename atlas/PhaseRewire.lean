import PhasePairLatch

namespace DeepThought.PhaseRewire
open DeepThought.PhasePairLatch DeepThought.PhaseSyndrome DeepThought.PhaseWordFlow
noncomputable section
variable {ι α : Type} [DecidableEq ι] [Fintype ι]

def column (x : ι → Word) : ι → Bit := fun i => digit (x i 0)
def stable (S : Set (Equiv.Perm ι)) (f : (ι → Bit) → α) :=
  ∀ σ ∈ S, ∀ x, f (column (network σ x)) = f (column x)
def edge (S : Set (Equiv.Perm ι)) (i j : ι) := ∃ σ ∈ S, σ i = j
def spike (i : ι) (b : Bit) : ι → Bit := fun r => if r = i then b else 0
def silent (f : (ι → Bit) → α) (d : ι → Bit) := ∀ a, f (a+d) = f a

omit [DecidableEq ι] [Fintype ι] in
theorem addSilent {f : (ι → Bit) → α} {d e : ι → Bit}
    (h : silent f d) (g : silent f e) : silent f (d+e) := by
  intro a
  rw [← add_assoc,g,h]

theorem edgeSilent {S : Set (Equiv.Perm ι)} {f : (ι → Bit) → α} (h : stable S f)
    {i j : ι} (e : edge S i j) (b : Bit) : silent f (spike j b - spike i b) := by
  obtain ⟨σ,hσ,rfl⟩ := e
  intro a
  let d := spike (σ i) b
  let x : ι → Word := fun r n => decide ((a r + if n = 1 then d r else 0) = 1)
  have dec : ∀ c : Bit, digit (decide (c = 1)) = c := by decide
  have first : column x = a := by
    funext r
    simp [column,x,dec]
  have second (r : ι) : digit (x r 1) = a r + d r := by simp [x,dec]
  have nx : column (network σ x) = a + (spike (σ i) b - spike i b) := by
    funext r
    have z : ∀ c : Bit, -c = c := by decide
    have v : digit (x (σ r) 0) = a (σ r) := congrFun first _
    have u : d (σ r) = spike i b r := by simp [d,spike]
    simp only [column,localStep,delta,second,v,u,Pi.add_apply,Pi.sub_apply]
    rw [add_sub_cancel_left,sub_eq_add_neg,z,add_assoc]
  simpa only [first,nx] using h σ hσ x

theorem pathSilent {S : Set (Equiv.Perm ι)} {f : (ι → Bit) → α} (h : stable S f)
    {i j : ι} (e : Relation.EqvGen (edge S) i j) (b : Bit) :
    silent f (spike j b - spike i b) := by
  induction e with
  | rel i j r => exact edgeSilent h r b
  | refl i => intro a; simp
  | symm i j r ih =>
    intro a
    have u := ih (a + (spike i b - spike j b))
    rw [show a + (spike i b - spike j b) + (spike j b - spike i b) = a by abel] at u
    exact u.symm
  | trans i j k r s ih it =>
    rw [show spike k b - spike i b = (spike j b - spike i b) + (spike k b - spike j b) by abel]
    exact addSilent ih it

def collect (r : ι → ι) (a : ι → Bit) : ι → Bit := ∑ i, spike (r i) (a i)

theorem collapse {S : Set (Equiv.Perm ι)} {f : (ι → Bit) → α} (h : stable S f)
    (r : ι → ι) (hr : ∀ i, Relation.EqvGen (edge S) i (r i)) (a : ι → Bit) :
    f (collect r a) = f a := by
  have t (s : Finset ι) : silent f (∑ i ∈ s, (spike (r i) (a i) - spike i (a i))) := by
    induction s using Finset.induction_on with
    | empty => intro x; simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact addSilent (pathSilent h (hr i) _) ih
  have u : ∑ i, spike i (a i) = a := by
    funext j
    simp [Finset.sum_apply,spike]
  have v := t Finset.univ a
  rw [Finset.sum_sub_distrib,u,add_sub_cancel] at v
  exact v

theorem collectStep (r : ι → ι) (σ : Equiv.Perm ι) (hr : ∀ i, r (σ i) = r i)
    (x : ι → Word) : collect r (column (network σ x)) = collect r (column x) := by
  have t : (∑ i, spike (r i) (delta (x (σ i)))) = ∑ i, spike (r i) (delta (x i)) := by
    simpa only [hr] using Equiv.sum_comp σ (fun i => spike (r i) (delta (x i)))
  have u (i : ι) : spike (r i) (column (network σ x) i) =
      spike (r i) (column x i) + spike (r i) (delta (x i)) +
        spike (r i) (delta (x (σ i))) := by
    funext j
    by_cases e : j = r i <;> simp [spike,e,column,localStep,delta]
  have z : ∀ d : Bit, d+d = 0 := by decide
  unfold collect
  simp only [u,Finset.sum_add_distrib,t,add_assoc]
  funext j
  simp [z]

theorem classification (S : Set (Equiv.Perm ι)) (f : (ι → Bit) → α)
    (r : ι → ι) (path : ∀ i, Relation.EqvGen (edge S) i (r i))
    (same : ∀ σ ∈ S, ∀ i, r (σ i) = r i) :
    stable S f ↔ ∀ a b, collect r a = collect r b → f a = f b := by
  constructor
  · intro h a b e
    rw [← collapse h r path a,← collapse h r path b,e]
  · intro h σ hs x
    exact h _ _ (collectStep r σ (same σ hs) x)

theorem connected (S : Set (Equiv.Perm ι)) (f : (ι → Bit) → α)
    (j : ι) (path : ∀ i, Relation.EqvGen (edge S) i j) :
    stable S f ↔ ∀ a b : ι → Bit, (∑ i, a i) = ∑ i, b i → f a = f b := by
  have eq (a : ι → Bit) : collect (fun _ => j) a = spike j (∑ i, a i) := by
    funext k
    by_cases h : k = j <;> simp [collect,Finset.sum_apply,spike,h]
  rw [classification S f (fun _ => j) path (by intros; rfl)]
  constructor
  · intro h a b e
    apply h
    rw [eq,eq,e]
  · intro h a b e
    rw [eq,eq] at e
    exact h a b (by simpa [spike] using congrFun e j)

def representative (S : Set (Equiv.Perm ι)) (i : ι) : ι :=
  Classical.choose (show ∃ j, Relation.EqvGen (edge S) i j from ⟨i,.refl i⟩)

omit [DecidableEq ι] [Fintype ι] in
theorem reaches (S : Set (Equiv.Perm ι)) (i : ι) :
    Relation.EqvGen (edge S) i (representative S i) :=
  Classical.choose_spec (show ∃ j, Relation.EqvGen (edge S) i j from ⟨i,.refl i⟩)

omit [DecidableEq ι] [Fintype ι] in
theorem sameGroup (S : Set (Equiv.Perm ι)) (i j : ι) :
    representative S i = representative S j ↔ Relation.EqvGen (edge S) i j := by
  constructor
  · intro h
    have t := reaches S i
    rw [h] at t
    exact .trans _ _ _ t (.symm _ _ (reaches S j))
  · intro h
    have e : Relation.EqvGen (edge S) i = Relation.EqvGen (edge S) j := by
      funext k
      exact propext ⟨fun t => .trans _ _ _ (.symm _ _ h) t,fun t => .trans _ _ _ h t⟩
    have aux (p q : ι → Prop) (hp : ∃ k, p k) (hq : ∃ k, q k) (he : p = q) :
        Classical.choose hp = Classical.choose hq := by subst q; rfl
    exact aux _ _ _ _ e

def totals (S : Set (Equiv.Perm ι)) (a : ι → Bit) (j : ι) :=
  ∑ i, if representative S i = j then a i else 0

theorem allReadouts (S : Set (Equiv.Perm ι)) (f : (ι → Bit) → α) :
    stable S f ↔ ∀ a b, totals S a = totals S b → f a = f b := by
  have e (a : ι → Bit) : totals S a = collect (representative S) a := by
    funext j
    simp [collect,Finset.sum_apply,spike,totals,eq_comm]
  have same (σ : Equiv.Perm ι) (hs : σ ∈ S) (i : ι) :
      representative S (σ i) = representative S i :=
    ((sameGroup S i (σ i)).mpr (.rel _ _ ⟨σ,hs,rfl⟩)).symm
  simp only [e]
  exact classification S f _ (reaches S) same

end
end DeepThought.PhaseRewire
