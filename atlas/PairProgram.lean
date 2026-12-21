import PortPairs
namespace DeepThought.PairProgram
open DeepThought.PortTour DeepThought.MirrorProgram DeepThought.PortPairs
noncomputable section
variable {X A : Type*} {R S : X → X} {out : X → Option A} {init : A → X} {N : ℕ}

section Tight
variable [Fintype X] [Fintype A] (p : Pairs R S)
  (s : Store (S ∘ R) init out N) (same : ∀ x, out (R x) = out x)
  (tight : Fintype.card X = Fintype.card A * (2*N+1))
include p s same tight

theorem full : Function.Surjective (Sum.elim init (face (N := N) R S init)) := by
  have ne (a : A) (v : (A × Fin N) × Bool) : init a ≠ face R S init v := by
    intro h
    have q := congrArg out h
    rw [s.blank] at q
    unfold face at q
    split at q
    · rw [same,label_of s] at q; contradiction
    · rw [label_of s] at q; contradiction
  apply ((Fintype.bijective_iff_injective_and_card _).mpr _).2
  constructor
  · rintro (a|u) (b|v) h
    · exact congrArg Sum.inl (s.distinct h)
    · exact (ne a v h).elim
    · exact (ne b u h.symm).elim
    · exact congrArg Sum.inr (both p s same h)
  · rw [tight,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool]
    ring

theorem blanks (a : A) : ∃ b, R (init a) = init b := by
  obtain ⟨(b|v),h⟩ := full p s same tight (R (init a))
  · exact ⟨b,h.symm⟩
  change face R S init v = R (init a) at h
  have q := congrArg out h
  rw [same,s.blank] at q
  unfold face at q
  split at q
  · rw [same,label_of s] at q; contradiction
  · rw [label_of s] at q; contradiction

variable (hn : 0 < N)
include hn

theorem ends (a : A) : ∃ b, (S ∘ R)^[N+1] (init a) = R ((S ∘ R)^[N] (init b)) := by
  let F := S ∘ R
  have m := PortPairs.reversible p same
  have no (b : A) (j : ℕ) (hj : j < N) (h : F^[N+1] (init a) = R (F^[j] (init b))) :
      False := by
    have e : F^[N] (init a) = R (F^[j+1] (init b)) := by
      apply (show Function.Injective F from s.rev)
      rw [← Function.iterate_succ_apply' F N, h, Function.iterate_succ_apply' F j]
      exact (m.reverse _).symm
    apply apart p s same (b,⟨j,hj⟩) (a,⟨N-1,by omega⟩)
    change R (F^[j+1] (init b)) = F^[N-1+1] (init a)
    rwa [Nat.sub_add_cancel hn,eq_comm]
  obtain ⟨(b|⟨⟨b,j⟩,(_|_)⟩),h⟩ := full p s same tight (F^[N+1] (init a))
  · obtain ⟨c,u⟩ := blanks p s same tight b
    exact (no c 0 hn (h.symm.trans (by change init b = R (init c); rw [← u,p.site _]))).elim
  · change F^[j.val+1] (init b) = F^[N+1] (init a) at h
    rw [Function.iterate_succ_apply' F j.val,Function.iterate_succ_apply' F N] at h
    exact (no_overlap s b a j.val N j.isLt le_rfl (s.rev h)).elim
  · change R (F^[j.val+1] (init b)) = F^[N+1] (init a) at h
    by_cases e : j.val+1 = N
    · exact ⟨b,by rw [e] at h; exact h.symm⟩
    exact (no b _ (by omega : j.val+1 < N) h.symm).elim

theorem forced : ∃ B U : A → A, Pairs B U ∧
    (∀ a, R (init a) = init (B a)) ∧
    (∀ a i, i ≤ N → (S ∘ R)^[N+1+i] (init a) =
      R ((S ∘ R)^[N-i] (init (U a)))) ∧
    (∀ a, (S ∘ R)^[2*N+1] (init a) = init (B (U a))) := by
  choose B hb using blanks p s same tight
  choose U hu using ends p s same tight hn
  let tip := fun a => R ((S ∘ R)^[N] (init a))
  have inj : Function.Injective tip :=
    p.site.injective.comp ((s.rev.iterate N).comp s.distinct)
  have t (a : A) : S (tip a) = tip (U a) := by
    simpa only [Function.iterate_succ_apply', Function.comp_apply] using hu a
  have path (a : A) (i : ℕ) (hi : i ≤ N) :
      (S ∘ R)^[N+1+i] (init a) = R ((S ∘ R)^[N-i] (init (U a))) := by
    rw [Nat.add_comm (N+1) i,Function.iterate_add_apply,hu]
    have q : (S ∘ R)^[N] (init (U a)) =
        (S ∘ R)^[i] ((S ∘ R)^[N-i] (init (U a))) := by
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le hi]
    rw [q,rewind (PortPairs.reversible p same)]
  refine ⟨B,U,⟨?_,?_,?_,?_⟩,hb,path,?_⟩
  · intro a
    apply s.distinct
    rw [← hb,← hb,p.site _]
  · intro a
    apply inj
    rw [← t,← t,p.link _]
  · intro a e
    exact p.distinct _ ((hb a).trans (congrArg init e))
  · intro a e
    exact p.across _ ((t a).trans (congrArg tip e))
  · intro a
    rw [show 2*N+1 = N+1+N by omega,path a N le_rfl,Nat.sub_self,
      Function.iterate_zero_apply,hb]

end Tight
section Build
variable {B U : A → A} (b : Pairs B U)
abbrev Grid (A : Type*) (N : ℕ) := A × Fin (2*N+1)

def site (B U : A → A) (x : Grid A N) : Grid A N :=
  if h : x.2.val = 0 then (B x.1,0) else (U x.1,⟨2*N+1-x.2.val,by omega⟩)

def link (B U : A → A) (x : Grid A N) : Grid A N :=
  if x.2.val ≤ 1 then (B x.1,⟨min (2*N) (1-x.2.val),by omega⟩)
  else (U x.1,⟨min (2*N) (2*N+2-x.2.val),by omega⟩)

def display (U : A → A) (x : Grid A N) :=
  if x.2.val = 0 then none else some (if x.2.val ≤ N then x.1 else U x.1)

def prog (B U : A → A) (b : Pairs B U) : Equiv.Perm A where
  toFun := B ∘ U
  invFun := U ∘ B
  left_inv x := by simp only [Function.comp_apply,b.site _,b.link _]
  right_inv x := by simp only [Function.comp_apply,b.link _,b.site _]

include b
theorem realization (hn : 0 < N) : Pairs (site (N := N) B U) (link B U) := by
  constructor
  · rintro ⟨a,i⟩
    by_cases h : i.val = 0
    · have e : i = 0 := Fin.ext h
      subst i
      simp [site,b.site a]
    have v : 2*N+1-i.val ≠ 0 := by omega
    simp [site,h,v,b.link a,Fin.ext_iff]
    omega
  · rintro ⟨a,i⟩
    by_cases h : i.val ≤ 1
    · have v : min (2*N) (1-i.val) ≤ 1 := by omega
      simp only [link,ite_eq_left h,ite_eq_left v,b.site a,Prod.mk.injEq,true_and,Fin.ext_iff]
      omega
    · have v : ¬ min (2*N) (2*N+2-i.val) ≤ 1 := by omega
      simp only [link,ite_eq_right h,ite_eq_right v,b.link a,Prod.mk.injEq,true_and,Fin.ext_iff]
      omega
  · rintro ⟨a,i⟩ e
    have q := congrArg Prod.fst e
    simp only [site] at q
    split at q
    · exact b.distinct a q
    · exact b.across a q
  · rintro ⟨a,i⟩ e
    have q := congrArg Prod.fst e
    simp only [link] at q
    split at q
    · exact b.distinct a q
    · exact b.across a q

theorem visible (x : Grid A N) : display U (site B U x) = display U x := by
  obtain ⟨a,i⟩ := x
  by_cases h : i.val = 0
  · simp [site,display,h]
  have v : 2*N+1-i.val ≠ 0 := by omega
  by_cases u : i.val ≤ N
  · have t : ¬ 2*N+1-i.val ≤ N := by omega
    simp [site,display,h,v,u,t,b.link a]
  · have t : 2*N+1-i.val ≤ N := by omega
    simp [site,display,h,v,u,t]

theorem action (hn : 0 < N) :
    (link B U ∘ site B U : Grid A N → _) = advance (prog B U b) := by
  funext x
  obtain ⟨a,i⟩ := x
  by_cases z : i.val = 0
  · simp [Function.comp_apply,site,link,z,advance,hn,b.site a,Fin.ext_iff]
    omega
  by_cases h : i.val < 2*N
  · have v : ¬ 2*N+1-i.val ≤ 1 := by omega
    simp only [Function.comp_apply,site,dite_eq_right z,link,ite_eq_right v,advance,
      dite_eq_left h,b.link a,Prod.mk.injEq,true_and,Fin.ext_iff]
    omega
  · have v : 2*N+1-i.val = 1 := by omega
    simp [Function.comp_apply,site,z,link,v,advance,h,prog]

theorem converse [Fintype A] (hn : 0 < N) :
    Pairs (site (N := N) B U) (link B U) ∧
    (∀ x : Grid A N, display U (site B U x) = display U x) ∧
    Store (link B U ∘ site B U) (fun a => (a,(0 : Fin (2*N+1)))) (display U) N ∧
    (∀ a, (link B U ∘ site B U)^[2*N+1] (a,(0 : Fin (2*N+1))) = (B (U a),0)) ∧
    Fintype.card (Grid A N) = Fintype.card A * (2*N+1) := by
  refine ⟨realization b hn,visible b,?_,?_,by simp [Grid]⟩
  · rw [action b hn]
    refine ⟨PortTour.reversible _,fun _ _ e => congrArg Prod.fst e,fun _ => rfl,?_⟩
    intro a i hi ui
    rw [stage _ _ _ (by omega)]
    simp [display,hi.ne',ui]
  · intro a
    rw [action b hn]
    exact wrap (prog B U b) (2*N) a

end Build
def dual (P : Equiv.Perm A) (z : A × Bool) : A × Bool :=
  (if z.2 then P.symm z.1 else P z.1, z.2)

def swapSide (z : A × Bool) := (z.1,!z.2)
def cross (P : Equiv.Perm A) (z : A × Bool) := swapSide (dual P z)

theorem compiler (P : Equiv.Perm A) : Pairs swapSide (cross P) ∧
    (∀ z, swapSide (cross P z) = dual P z) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  all_goals rintro ⟨x,(_|_)⟩ <;> simp [cross,swapSide,dual]

/-- On the whole alphabet, every product of the two matchings is exactly
a permutation alongside its inverse, up to relabelling. -/
theorem normal {B U : A → A} (b : Pairs B U) :
    ∃ D : Set A, ∃ P : Equiv.Perm D, ∃ code : (D × Bool) ≃ A,
      ∀ z, B (U (code z)) = code (dual P z) := by
  obtain ⟨tag,hb,hu,_⟩ := orientation b
  let D := {x : A | tag x = true}
  let P : Equiv.Perm D := {
    toFun := fun x => ⟨B (U x.val),by
      change tag (B (U x.val)) = true
      rw [hb,hu,Bool.not_not]; exact x.property⟩
    invFun := fun x => ⟨U (B x.val),by
      change tag (U (B x.val)) = true
      rw [hu,hb,Bool.not_not]; exact x.property⟩
    left_inv := fun x => Subtype.ext (by
      change U (B (B (U x.val))) = x.val
      rw [b.site _,b.link _])
    right_inv := fun x => Subtype.ext (by
      change B (U (U (B x.val))) = x.val
      rw [b.link _,b.site _]) }
  let f : D × Bool → A := fun z => if z.2 then B z.1.val else z.1.val
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x,hx⟩,(_|_)⟩ ⟨⟨y,hy⟩,(_|_)⟩ h
      · exact Prod.ext (Subtype.ext h) rfl
      · change x = B y at h
        change tag x = true at hx
        change tag y = true at hy
        rw [h,hb,hy] at hx
        contradiction
      · change B x = y at h
        change tag x = true at hx
        change tag y = true at hy
        rw [← h,hb,hx] at hy
        contradiction
      · exact Prod.ext (Subtype.ext (b.site.injective h)) rfl
    · intro x
      cases u : tag x with
      | false => exact ⟨(⟨B x,by change tag (B x) = true; simp [hb,u]⟩,true),b.site x⟩
      | true => exact ⟨(⟨x,u⟩,false),rfl⟩
  refine ⟨D,P,Equiv.ofBijective f bij,?_⟩
  rintro ⟨x,(_|_)⟩ <;> rfl

theorem run_both [Fintype A] (P : Equiv.Perm A) (hn : 0 < N) (z : A × Bool) (j : ℕ) :
    (link swapSide (cross P) ∘ site swapSide (cross P))^[j*(2*N+1)]
      (z,(0 : Fin (2*N+1))) = ((dual P)^[j] z,0) := by
  have h := (converse (compiler P).1 hn).2.2.2.1
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, h, (compiler P).2,
      Function.iterate_succ_apply']

end
end DeepThought.PairProgram
