import Alphabet
namespace DeepThought.MessageCost
open Finset PathPop Alphabet
open scoped Classical
noncomputable section
variable {d : ℕ} {A Q α : Type} [Fintype A] [Fintype Q]
variable (X : Q → A → Fin d → α)

structure Hidden : Prop where
  read : ∀ m k a b, X m a = X k b → m = k
  replace : ∀ m a i k, ∃ b, ∀ j, j ≠ i → X m a j = X k b j

def view (s : Finset (Fin d)) (p : Q × A) : ↥s → α := fun j => X p.1 p.2 j.val
def records (s : Finset (Fin d)) := univ.image (view X s)

variable {X}

theorem grow (h : Hidden X) (s : Finset (Fin d)) (i : Fin d) (hi : i ∉ s) :
    (records X s).card * Fintype.card Q ≤ (records X (insert i s)).card := by
  have pick (r : ↥(records X s)) : ∃ p, view X s p = r.val :=
    (mem_image.mp r.property).imp fun _ h => h.2
  choose p hp using pick
  have more (r : ↥(records X s)) (k : Q) := h.replace (p r).1 (p r).2 i k
  choose b hb using more
  let f : ↥(records X s) × Q → ↥(records X (insert i s)) :=
    fun z => ⟨view X (insert i s) (z.2,b z.1 z.2),mem_image_of_mem _ (mem_univ _)⟩
  have inj : Function.Injective f := by
    rintro ⟨r,k⟩ ⟨t,l⟩ e
    have eq (j : Fin d) (hj : j ∈ insert i s) :
        X k (b r k) j = X l (b t l) j :=
      congrFun (congrArg Subtype.val e) ⟨j,hj⟩
    have rt : r = t := by
      apply Subtype.ext
      rw [← hp r,← hp t]
      funext j
      have ne : j.val ≠ i := fun a => hi (a ▸ j.property)
      exact (hb r k j.val ne).trans ((eq _ (mem_insert_of_mem j.property)).trans
        (hb t l j.val ne).symm)
    subst t
    refine Prod.ext rfl ?_
    apply h.read k l (b r k) (b r l)
    funext j
    by_cases e : j = i
    · exact eq j (by simp [e])
    exact (hb r k j e).symm.trans (hb r l j e)
  simpa using Fintype.card_le_of_injective f inj

theorem expansion (h : Hidden X) (s t : Finset (Fin d)) (sub : s ⊆ t) :
    (records X s).card * Fintype.card Q ^ (t.card - s.card) ≤ (records X t).card := by
  suffices aux : ∀ u : Finset (Fin d), Disjoint s u →
      (records X s).card * Fintype.card Q ^ u.card ≤ (records X (s ∪ u)).card by
    have v := aux (t \ s) (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)
    rw [card_sdiff_of_subset sub,union_sdiff_of_subset sub] at v
    exact v
  intro u
  induction u using Finset.induction_on with
  | empty => intro _; rw [Finset.union_empty,card_empty,pow_zero,mul_one]
  | @insert i u hi ih =>
    intro e
    rw [disjoint_insert_right] at e
    rw [card_insert_of_notMem hi,pow_succ,← mul_assoc,union_insert]
    exact (Nat.mul_le_mul_right _ (ih e.2)).trans (grow h _ _ (by simp [e.1,hi]))

theorem floorBound [Nonempty A] [Nonempty Q] (h : Hidden X) (s : Finset (Fin d)) :
    Fintype.card Q ^ s.card ≤ (records X s).card := by
  have e : (records X ∅).card = 1 := by
    obtain ⟨p⟩ := (inferInstance : Nonempty (Q × A))
    apply card_eq_one.mpr
    refine ⟨view X ∅ p,?_⟩
    ext x
    rw [mem_singleton]
    constructor
    · intro _; funext j; exact False.elim (notMem_empty j.val j.property)
    · rintro rfl; exact mem_image_of_mem _ (mem_univ _)
  simpa [e] using expansion h ∅ s (empty_subset _)

variable [Nonempty A] [Nonempty Q]

theorem perMessage (h : Hidden X) (i : Fin d) (m : Q) :
    Fintype.card Q ^ (d-1) ≤ (univ.image (fun a => view X (univ.erase i) (m,a))).card := by
  have eq : records X (univ.erase i) = univ.image (fun a => view X (univ.erase i) (m,a)) := by
    apply Subset.antisymm
    · intro r hr
      obtain ⟨⟨k,a⟩,_,rfl⟩ := mem_image.mp hr
      obtain ⟨b,hb⟩ := h.replace k a i m
      exact mem_image.mpr ⟨b,mem_univ _,funext fun j => (hb _ (mem_erase.mp j.property).1).symm⟩
    · intro r hr
      obtain ⟨a,_,rfl⟩ := mem_image.mp hr
      exact mem_image_of_mem _ (mem_univ (m,a))
  rw [← eq]
  have u := floorBound h (univ.erase i)
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at u
  exact u

theorem minimum (h : Hidden X) (i : Fin d) :
    Fintype.card Q ^ (d-1) ≤ Fintype.card A := by
  obtain ⟨m⟩ := (inferInstance : Nonempty Q)
  exact (perMessage h i m).trans (card_image_le.trans (le_of_eq card_univ))

theorem equalCounts (h : Hidden X) (s : Finset (Fin d))
    (pos : 0 < d) (tight : Fintype.card A = Fintype.card Q ^ (d-1)) :
    (records X s).card = Fintype.card Q ^ s.card := by
  apply le_antisymm _ (floorBound h s)
  have w := expansion h s univ (subset_univ _)
  rw [card_univ,Fintype.card_fin] at w
  have c : (records X univ).card ≤ Fintype.card Q ^ d := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,tight,← pow_succ',Nat.sub_add_cancel pos]
  have b := w.trans c
  have l : s.card ≤ d := by simpa using card_le_univ s
  have eq : Fintype.card Q ^ d = Fintype.card Q ^ s.card * Fintype.card Q ^ (d-s.card) :=
    by rw [← pow_add,Nat.add_sub_of_le l]
  rw [eq] at b
  exact le_of_mul_le_mul_right b (pow_pos Fintype.card_pos _)

theorem noRepeats (h : Hidden X) (tight : Fintype.card A = Fintype.card Q ^ (d-1))
    (m : Q) (i : Fin d) (a b : A) (eq : ∀ j, j ≠ i → X m a j = X m b j) : a = b := by
  let V := fun a => view X (univ.erase i) (m,a)
  have c : (univ.image V).card = (univ : Finset A).card := by
    apply le_antisymm card_image_le
    rw [card_univ,tight]
    exact perMessage h i m
  have inj := card_image_iff.mp c
  exact inj (mem_univ a) (mem_univ b) (funext fun j => eq _ (mem_erase.mp j.property).1)

theorem forcedMatching (h : Hidden X) (tight : Fintype.card A = Fintype.card Q ^ (d-1))
    (m k : Q) : Anonymous (X m) (X k) := by
  intro i
  choose f hf using fun a => h.replace m a i k
  have inj : Function.Injective f := by
    intro a b e
    apply noRepeats h tight m i
    intro j ne
    rw [hf a j ne,hf b j ne,e]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩

section Build
variable {G : Type} [Fintype G] [AddCommGroup G] {n : ℕ}

def checkRow (m : G) (x : Fin n → G) : Fin (n+1) → G :=
  Fin.cons (m + ∑ i, x i) x

def tone (a : G) := wave ((Fintype.equivFin G) a).val
def bank (m : G) (x : Fin n → G) (j : Fin (n+1)) := tone (checkRow m x j)

theorem matchBank (m k : G) : Anonymous (bank (n := n) m) (bank k) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    refine ⟨Equiv.refl _,fun x j => ?_⟩
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [bank,checkRow]
  | succ i =>
    let u : Fin n → G := Pi.single i (m-k)
    have su : ∑ j, u j = m-k := by simp [u,Pi.single_apply]
    refine ⟨Equiv.addRight u,fun x j => ?_⟩
    cases j using Fin.cases with
    | zero =>
      intro _
      simp only [bank,checkRow,Fin.cons_zero,Equiv.coe_addRight,Pi.add_apply,sum_add_distrib,su]
      congr 1
      abel
    | succ j =>
      intro h
      have ne : j ≠ i := fun e => h (by rw [e])
      simp [bank,checkRow,u,Pi.single_apply,ne]

theorem sharp : Hidden (bank (n := n) (G := G)) ∧
    Fintype.card (Fin n → G) = Fintype.card G ^ n := by
  have inj : Function.Injective (tone (G := G)) :=
    fun _ _ e => (Fintype.equivFin G).injective (Fin.ext (distinctWaves e))
  refine ⟨⟨?_,?_⟩,by simp⟩
  · intro m k a b eq
    have e (i) : checkRow m a i = checkRow k b i := inj (congrFun eq i)
    have ab : a = b := funext fun i => by simpa [checkRow] using e i.succ
    simpa [checkRow,ab] using e 0
  · intro m a i k
    obtain ⟨e,h⟩ := matchBank (n := n) m k i
    exact ⟨e a,h a⟩

end Build

end
end DeepThought.MessageCost
