import Mathlib
namespace DeepThought.RecordOrder
variable {E : Type} (A : Set (Set E)) (R : E → E → Prop)

def Needs (i j : E) := ∀ s ∈ A, j ∈ s → i ∈ s
def records := {s : Set E | ∀ i j, R i j → j ∈ s → i ∈ s}
def Closed := (∀ B ⊆ A, ⋃₀ B ∈ A) ∧ (∀ B ⊆ A, ⋂₀ B ∈ A)
def PairOK (s : Set E) := ∀ j ∈ s, ∀ i ∉ s, ∃ t ∈ A, j ∈ t ∧ i ∉ t

theorem reflexive (i : E) : Needs A i i := fun _ _ h => h

theorem transitive (i j k : E) (a : Needs A i j) (b : Needs A j k) :
    Needs A i k := fun s h e => a s h (b s h e)

theorem sound : A ⊆ records (Needs A) := fun s h _ _ a b => a s h b

theorem uniqueOrder (refl : ∀ i, R i i) (trans : ∀ i j k, R i j → R j k → R i k) :
    Needs (records R) = R := by
  funext i j
  apply propext
  constructor
  · intro h
    exact h {k | R k j} (fun a b e f => trans a b j e f) (refl j)
  exact fun h s e => e i j h

theorem closedRecords : Closed (records R) := by
  constructor
  · intro B sub i j h e
    obtain ⟨s,b,t⟩ := Set.mem_sUnion.mp e
    exact Set.mem_sUnion.mpr ⟨s,b,sub b i j h t⟩
  intro B sub i j h e
  exact Set.mem_sInter.mpr (fun s b => sub b i j h (Set.mem_sInter.mp e s b))

theorem pairTest (s : Set E) : s ∈ records (Needs A) ↔ PairOK A s := by
  constructor
  · intro h j b i a
    by_contra! no
    exact a (h i j no b)
  intro test i j h b
  by_contra no
  obtain ⟨t,e,y,n⟩ := test j b i no
  exact n (h t e y)

theorem recover (cl : Closed A) : records (Needs A) = A := by
  apply Set.Subset.antisymm _ (sound A)
  intro s h
  let B (j : E) := {t ∈ A | j ∈ t}
  have cover : s = ⋃₀ ((fun j => ⋂₀ B j) '' s) := by
    ext i
    constructor
    · exact fun b => Set.mem_sUnion.mpr ⟨_,⟨i,b,rfl⟩,Set.mem_sInter.mpr (fun _ e => e.2)⟩
    intro b
    obtain ⟨_,⟨j,e,rfl⟩,m⟩ := Set.mem_sUnion.mp b
    exact h i j (fun t ht q => Set.mem_sInter.mp m t ⟨ht,q⟩) e
  rw [cover]
  apply cl.1
  rintro _ ⟨j,_,rfl⟩
  exact cl.2 (B j) (fun _ e => e.1)

theorem exactOrder : (∃ r : E → E → Prop, (∀ i, r i i) ∧
    (∀ i j k, r i j → r j k → r i k) ∧ records r = A) ↔ Closed A := by
  constructor
  · rintro ⟨r,_,_,rfl⟩
    exact closedRecords r
  exact fun h => ⟨Needs A,reflexive A,transitive A,recover A h⟩

theorem pairComplete : Closed A ↔ ∀ s, PairOK A s → s ∈ A := by
  constructor
  · intro cl s h
    exact (recover A cl) ▸ ((pairTest A s).mpr h)
  intro full
  have e : records (Needs A) = A := Set.Subset.antisymm
    (fun s a => full s ((pairTest A s).mp a)) (sound A)
  exact (exactOrder A).mp ⟨_,reflexive A,transitive A,e⟩

def exceptOne (bad : Set E) := {s : Set E | s ≠ bad}

theorem invisible (bad D s : Set E) (proper : D ≠ Set.univ) :
    ∃ t ∈ exceptOne bad, ∀ i ∈ D, i ∈ t ↔ i ∈ s := by
  obtain ⟨k,hk⟩ := Set.nonempty_compl.mpr proper
  by_cases e : k ∈ bad
  · refine ⟨s \ {k},fun eq => ?_,?_⟩
    · rw [← eq] at e; exact e.2 rfl
    intro i hi
    have ne : i ≠ k := fun a => hk (a ▸ hi)
    simp [ne]
  refine ⟨insert k s,fun eq => e (eq ▸ Set.mem_insert k s),?_⟩
  intro i hi
  have ne : i ≠ k := fun a => hk (a ▸ hi)
  simp [ne]

theorem obstruction (bad : Set E) (i j : E) (a : i ∈ bad) (b : j ∈ bad)
    (ne : i ≠ j) : ¬ Closed (exceptOne bad) := by
  intro cl
  have sub : {bad \ {i},bad \ {j}} ⊆ exceptOne bad := by
    rintro _ (rfl|h)
    · intro eq; rw [← eq] at a; exact a.2 rfl
    rw [Set.mem_singleton_iff] at h
    subst h
    intro eq; rw [← eq] at b; exact b.2 rfl
  apply cl.1 _ sub
  ext x
  simp only [Set.sUnion_pair,Set.mem_union,Set.mem_sdiff,Set.mem_singleton_iff]
  grind

def avoids (bad : Set E) (r : E → ℕ) := ∀ n : ℕ, {i | r i < n} ≠ bad

theorem blocks (bad : Set E) (r : E → ℕ) (i j : E)
    (inside : i ∈ bad) (outside : j ∉ bad) (early : r j ≤ r i) : avoids bad r := by
  intro n eq
  have e : r i < n := (show i ∈ {k | r k < n} by rw [eq]; exact inside)
  apply outside
  rw [← eq]
  exact lt_of_le_of_lt early e

theorem localHistory [Fintype E] (bad D : Set E) (inh : bad.Nonempty)
    (missing : bad ≠ Set.univ) (proper : D ≠ Set.univ) (r : E → ℕ)
    (inj : Function.Injective r) :
    ∃ g : E → ℕ, Function.Injective g ∧ avoids bad g ∧
      ∀ i ∈ D, ∀ j ∈ D, (g i < g j ↔ r i < r j) := by
  classical
  obtain ⟨k,hk⟩ := Set.nonempty_compl.mpr proper
  let top := Finset.univ.sup r
  let g := fun i => if i = k then (if k ∈ bad then top+2 else 0) else r i+1
  have hi (i : E) : r i ≤ top := Finset.le_sup (f := r) (Finset.mem_univ i)
  refine ⟨g,?_,?_,?_⟩
  · intro i j eq
    have := hi i
    have := hi j
    unfold g at eq
    split_ifs at eq <;> first | omega | exact inj (by omega) | grind
  · by_cases e : k ∈ bad
    · obtain ⟨j,hj⟩ := Set.nonempty_compl.mpr missing
      have ne : j ≠ k := fun h => hj (h.symm ▸ e)
      apply blocks bad g k j e hj
      simp [g,e,ne]
      have := hi j
      omega
    obtain ⟨i,h⟩ := inh
    apply blocks bad g i k h e
    simp [g,e]
  intro i a j b
  have u : i ≠ k := fun e => hk (e ▸ a)
  have v : j ≠ k := fun e => hk (e ▸ b)
  simp [g,u,v]

section Frequencies
open Finset
variable {I : Type} [Fintype I] [LinearOrder I]
abbrev Label (I : Type) := I × ZMod 2

def Before (x : I → ZMod 2) (a b : Label I) :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 = x a.1 ∧ b.2 ≠ x a.1)

def SameOn (D : Set (Label I)) (x y : I → ZMod 2) :=
  ∀ a ∈ D, ∀ b ∈ D, Before x a b ↔ Before y a b

def toggle (i : I) : Equiv.Perm (I → ZMod 2) :=
  Equiv.addRight (fun j => if j = i then 1 else 0)

omit [Fintype I] in
theorem unseenFlip (D : Set (Label I)) (a : Label I) (ha : a ∉ D) (x : I → ZMod 2) :
    SameOn D x (toggle a.1 x) := by
  rintro ⟨i,u⟩ p ⟨j,v⟩ q
  by_cases e : i = a.1
  · subst i
    by_cases f : j = a.1
    · subst j
      have h : u = v := by
        have left : u ≠ a.2 := fun z => ha (by rw [z] at p; exact p)
        have right : v ≠ a.2 := fun z => ha (by rw [z] at q; exact q)
        have two : ∀ x y z : ZMod 2, x ≠ z → y ≠ z → x = y := by decide
        exact two _ _ _ left right
      subst v
      simp [Before]
    simp [Before,Ne.symm f]
  have z : toggle a.1 x i = x i := by
    change x i + (if i = a.1 then 1 else 0) = x i
    simp [e]
  simp [Before,z]

theorem flipSum (i : I) (x : I → ZMod 2) :
    ∑ j, toggle i x j = (∑ j, x j) + 1 := by
  change ∑ j, (x j + if j = i then 1 else 0) = _
  simp [Finset.sum_add_distrib]

theorem equalCounts (D : Set (Label I)) (proper : D ≠ Set.univ)
    (test : (I → ZMod 2) → ℕ) (localTest : ∀ x y, SameOn D x y → test x = test y) :
    (∑ x, if (∑ i, x i) = (0 : ZMod 2) then test x else 0) =
    (∑ x, if (∑ i, x i) = (1 : ZMod 2) then test x else 0) := by
  obtain ⟨a,h⟩ := Set.nonempty_compl.mpr proper
  rw [← Equiv.sum_comp (toggle a.1) (fun x => if (∑ i, x i) = 1 then test x else 0)]
  apply sum_congr rfl
  intro x _
  rw [flipSum,← localTest x _ (unseenFlip D a h x)]
  simp

omit [Fintype I] in
theorem fullRead (x y : I → ZMod 2) (h : SameOn Set.univ x y) : x = y := by
  funext i
  have u := (h (i,x i) (Set.mem_univ _) (i,x i+1) (Set.mem_univ _)).mp
    (Or.inr ⟨rfl,rfl,by simp⟩)
  exact (u.resolve_left (lt_irrefl i)).2.1

end Frequencies
end DeepThought.RecordOrder
