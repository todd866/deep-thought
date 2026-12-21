import AgeMirror
namespace DeepThought.PortPairs
open DeepThought.PortTour DeepThought.MirrorProgram
open scoped Classical
noncomputable section

variable {X A : Type*} {R S : X → X} {out : X → Option A} {init : A → X} {N : ℕ}

structure Pairs (R S : X → X) : Prop where
  site : Function.Involutive R
  link : Function.Involutive S
  distinct : ∀ x, R x ≠ x
  across : ∀ x, S x ≠ x

variable (p : Pairs R S)
include p

theorem reversible (same : ∀ x, out (R x) = out x) :
    Mirror (S ∘ R) R out := by
  refine ⟨p.site,?_,same⟩
  intro x
  simp only [Function.comp_apply,p.site _,p.link _]

/-- A reflected starting port cannot occur at any forward distance. -/
theorem separate (x : X) (n : ℕ) : (S ∘ R)^[n] x ≠ R x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => exact (p.distinct x).symm
  | one => exact p.across (R x)
  | more n ih _ =>
    intro h
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply (S ∘ R) n] at h
    apply ih ((S ∘ R) x)
    apply (p.link.injective.comp p.site.injective)
    exact h.trans ((reversible p (out := fun _ => (none : Option Unit))
      (fun _ => rfl)).reverse x).symm

def strand (F : X → X) (x : X) := {y | ∃ i j : ℕ, F^[i] x = F^[j] y}

omit p in
theorem advance_strand (F : X → X) (x : X) : strand F (F x) = strand F x := by
  ext y
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨i+1,j,by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨i,j,h⟩
    exact ⟨i,j+1,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',
      h,Function.iterate_succ_apply']⟩

theorem distinct_strands (x : X) : strand (S ∘ R) x ≠ strand (S ∘ R) (R x) := by
  intro e
  have v : R x ∈ strand (S ∘ R) x := e.symm ▸ (show R x ∈ strand (S ∘ R) (R x) from ⟨0,0,rfl⟩)
  obtain ⟨i,j,h⟩ := v
  have inj := p.link.injective.comp p.site.injective
  rcases le_total j i with l|l
  · apply separate p x (i-j)
    apply inj.iterate j
    rwa [← Function.iterate_add_apply, Nat.add_sub_of_le l]
  · apply separate p (R x) (j-i)
    rw [p.site x]
    apply inj.iterate i
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le l,h]

/-- One arbitrary choice per unordered pair. The choice supplies no preferred sign. -/
theorem orientation : ∃ b : X → Bool, (∀ x, b (R x) = !(b x)) ∧
    (∀ x, b (S x) = !(b x)) ∧ (∀ x, b ((S ∘ R) x) = b x) := by
  let t := strand (S ∘ R)
  let pick : Set (Set X) → Set X := fun u => if h : u.Nonempty then h.choose else ∅
  let b := fun x => decide (pick {t x,t (R x)} = t x)
  have flip (x : X) : b (R x) = !(b x) := by
    have ne : t x ≠ t (R x) := distinct_strands p x
    have hn : ({t x,t (R x)} : Set (Set X)).Nonempty := ⟨_,Set.mem_insert ..⟩
    have mem : pick {t x,t (R x)} ∈ ({t x,t (R x)} : Set (Set X)) := by
      simp only [pick,dite_eq_left hn]
      exact hn.choose_spec
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at mem
    unfold b
    rw [p.site x, Set.pair_comm (t (R x)) (t x)]
    rcases mem with h|h <;> simp [h,ne,Ne.symm ne]
  have stay (x : X) : b ((S ∘ R) x) = b x := by
    have h : t (R ((S ∘ R) x)) = t (R x) := by
      unfold t
      rw [← advance_strand (S ∘ R) (R ((S ∘ R) x))]
      simp only [Function.comp_apply,p.site _,p.link _]
    unfold b
    rw [h,show t ((S ∘ R) x) = t x from advance_strand _ _]
  refine ⟨b,flip,?_,stay⟩
  intro x
  have h := stay (R x)
  simpa only [Function.comp_apply,p.site x,flip x] using h

variable (s : Store (S ∘ R) init out N) (same : ∀ x, out (R x) = out x)
include s same

def front (R S : X → X) (init : A → X) (v : A × Fin N) :=
  (S ∘ R)^[v.2.val+1] (init v.1)

def face (R S : X → X) (init : A → X) (v : (A × Fin N) × Bool) :=
  if v.2 then R (front R S init v.1) else front R S init v.1

omit p same in
theorem label_of (v : A × Fin N) : out (front R S init v) = some v.1 :=
  s.holds _ _ (by omega) (by omega)

theorem apart (u v : A × Fin N) : R (front R S init u) ≠ front R S init v := by
  rintro h
  have e := congrArg out h
  rw [same, label_of s u, label_of s v, Option.some.injEq] at e
  obtain ⟨b,hb,_,hf⟩ := orientation p
  have stable (i : ℕ) (x : X) : b ((S ∘ R)^[i] x) = b x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', hf, ih]
  have q := congrArg b h
  unfold front at q
  rw [hb,stable,stable,e] at q
  cases c : b (init v.1) <;> simp [c] at q

omit p same in
theorem front_inj : Function.Injective (front (N := N) R S init) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have t : (a,(⟨i.val+1,by omega⟩ : Fin (N+1))) =
      (b,(⟨j.val+1,by omega⟩ : Fin (N+1))) := disjoint s h
  simpa [Fin.ext_iff] using t

theorem both : Function.Injective (face (N := N) R S init) := by
  rintro ⟨u,(_|_)⟩ ⟨v,(_|_)⟩ h
  · exact Prod.ext (front_inj s h) rfl
  · exact (apart p s same v u h.symm).elim
  · exact (apart p s same u v h).elim
  · exact Prod.ext (front_inj s (p.site.injective h)) rfl

theorem price [Fintype X] [Fintype A] :
    Fintype.card A * (2*N+1) ≤ Fintype.card X := by
  have distinct (a : A) (v : (A × Fin N) × Bool) : init a ≠ face R S init v := by
    intro h
    have q := congrArg out h
    rw [s.blank] at q
    unfold face at q
    split at q
    · rw [same,label_of s] at q; contradiction
    · rw [label_of s] at q; contradiction
  have inj : Function.Injective (Sum.elim init (face (N := N) R S init)) := by
    rintro (a|u) (b|v) h
    · exact congrArg Sum.inl (s.distinct h)
    · exact (distinct a v h).elim
    · exact (distinct b u h.symm).elim
    · exact congrArg Sum.inr (both p s same h)
  have l := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at l
  convert l using 1
  ring

/-- Even an unoriented site admits an age assignment on all promised visits. -/
theorem age : ∃ D : X → ℕ, AgeMirror.Dial (S ∘ R) R init D N 0 := by
  let f := face (N := N) R S init
  let read := fun v : (A × Fin N) × Bool => v.1.2.val+1
  let D := Function.extend f read (fun _ => (0 : ℕ))
  have ok (v) : D (f v) = read v := (both p s same).extend_apply _ _ v
  have flip (v : A × Fin N) (b : Bool) : R (f (v,b)) = f (v,!b) := by
    cases b <;> simp [f, face, p.site _]
  refine ⟨D,?_,?_⟩
  · intro x
    by_cases h : ∃ v, f v = x
    · obtain ⟨⟨v,b⟩,rfl⟩ := h
      rw [flip,ok,ok]
    · have q : ¬ ∃ v, f v = R x := by
        rintro ⟨⟨v,b⟩,w⟩
        apply h
        exact ⟨(v,!b), by rw [← flip,w,p.site x]⟩
      simp [D,h,q]
  · intro a i hi le
    cases i with
    | zero => omega
    | succ i =>
      have u : D ((S ∘ R)^[i+1] (init a)) = i+1 := ok ((a,⟨i,by omega⟩),false)
      rw [u]; omega

omit p s same in
theorem even_size [Fintype X] (p : Pairs R S) : Even (Fintype.card X) := by
  obtain ⟨b,h,_,_⟩ := orientation p
  let Y := {x : X // b x = true}
  let f : Y × Bool → X := fun v => if v.2 then v.1.val else R v.1.val
  have eq : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x,hx⟩,(_|_)⟩ ⟨⟨y,hy⟩,(_|_)⟩ e
      · exact Prod.ext (Subtype.ext (p.site.injective e)) rfl
      · change R x = y at e
        rw [← e,h,hx] at hy
        contradiction
      · change x = R y at e
        rw [e,h,hy] at hx
        contradiction
      · exact Prod.ext (Subtype.ext e) rfl
    · intro x
      cases u : b x with
      | false => exact ⟨(⟨R x,by simp [h,u]⟩,false),p.site x⟩
      | true => exact ⟨(⟨x,u⟩,true),rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f eq), Fintype.card_prod,Fintype.card_bool]
  exact ⟨Fintype.card Y, by omega⟩

theorem sites [Fintype X] [Fintype A] :
    Fintype.card A * N + (Fintype.card A + 1)/2 ≤ Fintype.card X / 2 := by
  obtain ⟨u,h⟩ := even_size p
  have l := price p s same
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc] at l
  omega

omit p s same
abbrev Ring (A : Type*) (N : ℕ) := Bool × (A × Fin (2*N+1))

def walk (x : Ring A N) : Ring A N := (x.1, advance (Equiv.refl A) x.2)
def turn (x : Ring A N) : Ring A N := (!x.1, AgeMirror.mirror x.2)
def showAt (x : Ring A N) : Option (Bool × A) :=
  if x.2.2.val = 0 then none else some ((if x.2.2.val ≤ N then x.1 else !x.1),x.2.1)
def prepare (N : ℕ) (a : Bool × A) : Ring A N := (a.1,a.2,0)

theorem ring_pairs (A : Type*) (N : ℕ) :
    Pairs (turn : Ring A N → _) (walk ∘ turn) := by
  have h := AgeMirror.symmetry A (2*N)
  have inv : Function.Involutive (turn : Ring A N → _) := by
    intro x
    exact Prod.ext (Bool.not_not _) (h.inv x.2)
  constructor
  · exact inv
  · intro x
    exact Prod.ext (Bool.not_not _) ((h.reverse (AgeMirror.mirror x.2)).trans (h.inv x.2))
  · intro x e
    have b : (!x.1) = x.1 := congrArg Prod.fst e
    cases x.1 <;> simp_all
  · intro x e
    have b : (!x.1) = x.1 := congrArg Prod.fst e
    cases x.1 <;> simp_all

theorem ring_labels (x : Ring A N) : showAt (turn x) = showAt x := by
  obtain ⟨b,a,i⟩ := x
  by_cases z : i.val = 0
  · simp [showAt, turn, AgeMirror.mirror,z]
  have l : 2*N+1-i.val ≠ 0 := by omega
  by_cases u : i.val ≤ N
  · have v : ¬ 2*N+1-i.val ≤ N := by omega
    simp [showAt, turn, AgeMirror.mirror,z,l,u,v]
  · have v : 2*N+1-i.val ≤ N := by omega
    simp [showAt, turn, AgeMirror.mirror,z,l,u,v]

theorem ring_store (A : Type*) (N : ℕ) :
    Store ((walk ∘ turn) ∘ turn) (prepare (A := A) N) showAt N := by
  have p := ring_pairs A N
  have e : ((walk ∘ turn) ∘ turn : Ring A N → _) = walk := by
    funext x
    exact congrArg walk (p.site x)
  constructor
  · exact p.link.injective.comp p.site.injective
  · rintro ⟨b,a⟩ ⟨d,c⟩ h
    simpa [prepare] using h
  · intro a
    simp [prepare,showAt]
  · rintro ⟨b,a⟩ i hi ui
    rw [e]
    have t : walk^[i] (prepare N (b,a)) = (b,(a,⟨i,by omega⟩)) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have u : i < 2*N := by omega
        have q : walk^[i] (prepare N (b,a)) = (b,(a,⟨i,by omega⟩)) := by
          by_cases z : i = 0
          · subst i; rfl
          exact ih (by omega) (by omega)
        rw [Function.iterate_succ_apply',q]
        simp [walk,advance,u]
    rw [t]
    simp [showAt,hi.ne',ui]

theorem ring_size (A : Type*) [Fintype A] (N : ℕ) :
    Fintype.card (Ring A N) = Fintype.card (Bool × A) * (2*N+1) := by
  simp [Ring,mul_assoc]

/-- One unpaired message traverses a ring of N+1 sites in one direction. -/
abbrev Solo (N : ℕ) := Bool × (Unit × Fin (N+1))
def soloR (x : Solo N) : Solo N := (!x.1, AgeMirror.mirror x.2)
def soloS (x : Solo N) : Solo N := (!x.1, advance (Equiv.refl Unit) (AgeMirror.mirror x.2))
def soloInit (N : ℕ) (_ : Unit) : Solo N := (false,(),0)

theorem solo_pairs (N : ℕ) : Pairs (soloR (N := N)) soloS := by
  have h := AgeMirror.symmetry Unit N
  constructor
  · intro x
    exact Prod.ext (Bool.not_not _) (h.inv x.2)
  · intro x
    exact Prod.ext (Bool.not_not _) ((h.reverse (AgeMirror.mirror x.2)).trans (h.inv x.2))
  · intro x e
    have b : (!x.1) = x.1 := congrArg Prod.fst e
    cases x.1 <;> simp_all
  · intro x e
    have b : (!x.1) = x.1 := congrArg Prod.fst e
    cases x.1 <;> simp_all

theorem solo_store (N : ℕ) :
    Store (soloS ∘ soloR) (soloInit N) (fun x => pointer x.2) N := by
  have h := AgeMirror.symmetry Unit N
  have v := solo_pairs N
  refine ⟨v.link.injective.comp v.site.injective,fun _ _ _ => Subsingleton.elim ..,
    fun _ => rfl,?_⟩
  intro a i hi ui
  have t (j : ℕ) : ((soloS ∘ soloR)^[j] (soloInit N a)).2 =
      (advance (N := N) (Equiv.refl Unit))^[j] (a,0) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (advance _)]
      simp only [Function.comp_apply, soloS,soloR,h.inv _,ih]
  rw [t]
  exact (realize (Equiv.refl Unit) N).holds a i hi ui

def oddOut (x : Ring A N ⊕ Solo N) : Option ((Bool × A) ⊕ Unit) :=
  Sum.elim (fun y => (showAt y).map Sum.inl) (fun y => (pointer y.2).map Sum.inr) x

theorem odd_pairs (A : Type*) (N : ℕ) :
    Pairs (Sum.map turn soloR : Ring A N ⊕ Solo N → _) (Sum.map (walk ∘ turn) soloS) := by
  have a := ring_pairs A N
  have b := solo_pairs N
  constructor
  · rintro (x|x) <;> simp [a.site _, b.site _]
  · rintro (x|x) <;> exact congrArg _ (by first | exact a.link x | exact b.link x)
  · rintro (x|x) <;> simp [a.distinct,b.distinct]
  · rintro (x|x)
    · exact fun h => a.across x (Sum.inl.inj h)
    · exact fun h => b.across x (Sum.inr.inj h)

theorem odd_labels (x : Ring A N ⊕ Solo N) :
    oddOut (Sum.map turn soloR x) = oddOut x := by
  cases x with
  | inl x => simp [oddOut,ring_labels]
  | inr x => exact congrArg (Option.map Sum.inr) ((AgeMirror.symmetry Unit N).same x.2)

theorem odd_store (A : Type*) (N : ℕ) :
    Store ((Sum.map (walk ∘ turn) soloS) ∘ (Sum.map turn soloR))
      (Sum.map (prepare (A := A) N) (soloInit N)) oddOut N := by
  have v := odd_pairs A N
  have a := ring_store A N
  have b := solo_store N
  refine ⟨v.link.injective.comp v.site.injective,?_,?_,?_⟩
  · rintro (x|x) (y|y) h <;> simp [a.distinct.eq_iff] at h ⊢; assumption
  · rintro (x|x)
    · exact congrArg (Option.map Sum.inl) (a.blank x)
    · exact congrArg (Option.map Sum.inr) (b.blank x)
  · rintro (x|x) i hi ui
    · have t := Function.Semiconj.iterate_right (show Function.Semiconj
        (Sum.inl : Ring A N → Ring A N ⊕ Solo N) ((walk ∘ turn) ∘ turn)
        ((Sum.map (walk ∘ turn) soloS) ∘ (Sum.map turn soloR)) from fun _ => rfl) i
      rw [Sum.map_inl,← t.eq]
      exact congrArg (Option.map Sum.inl) (a.holds x i hi ui)
    · have t := Function.Semiconj.iterate_right (show Function.Semiconj
        (Sum.inr : Solo N → Ring A N ⊕ Solo N) (soloS ∘ soloR)
        ((Sum.map (walk ∘ turn) soloS) ∘ (Sum.map turn soloR)) from fun _ => rfl) i
      rw [Sum.map_inr,← t.eq]
      exact congrArg (Option.map Sum.inr) (b.holds x i hi ui)

theorem odd_size (A : Type*) [Fintype A] (N : ℕ) :
    Fintype.card (Ring A N ⊕ Solo N) = Fintype.card ((Bool × A) ⊕ Unit) * (2*N+1) + 1 := by
  simp [Solo]
  ring

end
end DeepThought.PortPairs
