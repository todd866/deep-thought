import Mathlib
namespace DeepThought.RecordSchedule
open scoped Classical
noncomputable section
variable {S A H : Type} [Fintype S] [Fintype H]
variable (T : Equiv.Perm S) (view : S → A) (start : A → S) (blank : H)

def Realizes (F : Equiv.Perm (A × H)) :=
  ∀ a n, (F^[n] (a,blank)).1 = view (T^[n] (start a))

def Reach := ∀ s : S, ∃ a n, T^[n] (start a) = s
def Separated := ∀ s t : S, (∀ k, view (T^[k] s) = view (T^[k] t)) → s = t

theorem necessary (reach : Reach T start) (dist : Separated T view)
    (F : Equiv.Perm (A × H)) (ok : Realizes T view start blank F) (a : A) :
    Fintype.card {s // view s = a} ≤ Fintype.card H := by
  unfold Reach at reach
  choose initial time hits using reach
  let run (s : S) := F^[time s] (initial s,blank)
  have e (s : S) (k : ℕ) : (F^[k] (run s)).1 = view (T^[k] s) := by
    unfold run
    rw [← Function.iterate_add_apply,ok,Function.iterate_add_apply,hits]
  apply Fintype.card_le_of_injective (fun s : {s // view s = a} => (run s.val).2)
  intro s t same
  have eq : run s.val = run t.val := Prod.ext
    ((e s.val 0).trans (s.property.trans (t.property.symm.trans (e t.val 0).symm))) same
  apply Subtype.ext
  apply dist
  intro k
  rw [← e,← e,eq]

theorem sufficient (ready : ∀ a, view (start a) = a)
    (bound : ∀ a, Fintype.card {s // view s = a} ≤ Fintype.card H) :
    ∃ F : Equiv.Perm (A × H), Realizes T view start blank F := by
  classical
  have lab (a : A) : ∃ e : {s // view s = a} ↪ H, e ⟨start a,ready a⟩ = blank := by
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (bound a)
    refine ⟨f.trans (Equiv.swap (f ⟨start a,ready a⟩) blank).toEmbedding,?_⟩
    simp
  choose tag mark using lab
  let enc (s : S) : A × H := (view s,tag (view s) ⟨s,rfl⟩)
  have atView (s : S) (a : A) (e : view s = a) : enc s = (a,tag a ⟨s,e⟩) := by
    subst a; rfl
  have inj : Function.Injective enc := by
    intro s t eq
    have v : view s = view t := congrArg Prod.fst eq
    rw [atView s _ v,atView t _ rfl] at eq
    exact congrArg Subtype.val ((tag (view t)).injective (congrArg Prod.snd eq))
  let E := Equiv.ofInjective enc inj
  let F := T.extendDomain E
  have step (s : S) : F (enc s) = enc (T s) := by
    change T.extendDomain E (E s).val = (E (T s)).val
    simp
  have run (a : A) (n : ℕ) : F^[n] (a,blank) = enc (T^[n] (start a)) := by
    induction n with
    | zero => rw [Function.iterate_zero_apply,Function.iterate_zero_apply,atView _ a (ready a),mark]
    | succ n ih => rw [Function.iterate_succ_apply',ih,step,Function.iterate_succ_apply']
  exact ⟨F,fun a n => congrArg Prod.fst (run a n)⟩

theorem criterion (ready : ∀ a, view (start a) = a)
    (reach : Reach T start) (dist : Separated T view) :
    (∃ F : Equiv.Perm (A × H), Realizes T view start blank F) ↔
      ∀ a, Fintype.card {s // view s = a} ≤ Fintype.card H :=
  ⟨fun ⟨F,h⟩ => necessary T view start blank reach dist F h,sufficient T view start blank ready⟩

section Period
variable {P : ℕ} [NeZero P] [Fintype A] [Zero A]
abbrev Trace (A : Type) [Zero A] (P : ℕ) := Option ({a : A // a ≠ 0} × ZMod P)
def turn : Equiv.Perm (Trace A P) := Equiv.optionCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight 1))
def beginAt (a : A) : Trace A P := if h : a = 0 then none else some (⟨a,h⟩,0)
variable (f : {a : A // a ≠ 0} → ZMod P → A)
def showAt : Trace A P → A
  | none => 0
  | some (a,i) => f a i

omit [NeZero P] [Fintype A] in
theorem spin (a : {a : A // a ≠ 0}) (i : ZMod P) (k : ℕ) :
    turn^[k] (some (a,i) : Trace A P) = some (a,i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ,← add_assoc]
    rfl

omit [NeZero P] [Fintype A] in
theorem rest (k : ℕ) : (turn : Equiv.Perm (Trace A P))^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl

omit [Fintype A] in
theorem reachable : Reach (turn : Equiv.Perm (Trace A P)) beginAt := by
  rintro (_|⟨a,i⟩)
  · exact ⟨0,0,by simp [beginAt]⟩
  exact ⟨a.val,i.val,by simp [beginAt,a.property,spin]⟩

omit [Fintype A] in
theorem marked (init : ∀ a, f a 0 = a.val)
    (mark : ∀ a i, (f a i ≠ 0 ∧ f a (i+1) = 0) ↔ i = 0) :
    Separated turn (showAt f) := by
  have distinguish (a : {a : A // a ≠ 0}) (i : ZMod P) (t : Trace A P)
      (e : ∀ k : ℕ, showAt f (turn^[k] (some (a,i))) = showAt f (turn^[k] t)) :
      some (a,i) = t := by
    have u := e (-i).val
    have v := e ((-i).val+1)
    cases t with
    | none =>
      simp only [spin,rest,showAt,ZMod.natCast_zmod_val,add_neg_cancel,init] at u
      exact False.elim (a.property u)
    | some z =>
      obtain ⟨b,j⟩ := z
      simp only [spin,showAt,ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_one,← add_assoc,
        add_neg_cancel,init] at u v
      have m := (mark a 0).mpr rfl
      have eq := (mark b (j + -i)).mp ⟨by rw [← u]; exact a.property,
        by rw [← v]; exact m.2⟩
      rw [eq,init] at u
      have ab : a = b := Subtype.ext u
      have ji : j = i := sub_eq_zero.mp (by rw [sub_eq_add_neg,eq])
      rw [ab,ji]
  rintro (_|⟨a,i⟩) t e
  · cases t with
    | none => rfl
    | some z => exact (distinguish z.1 z.2 none (fun k => (e k).symm)).symm
  exact distinguish a i t e

theorem periodic (init : ∀ a, f a 0 = a.val)
    (mark : ∀ a i, (f a i ≠ 0 ∧ f a (i+1) = 0) ↔ i = 0) :
    (∃ F : Equiv.Perm (A × H), Realizes turn (showAt f) beginAt blank F) ↔
      ∀ a, Fintype.card {s // showAt f s = a} ≤ Fintype.card H := by
  apply criterion _ _ _ _ _ reachable (marked f init mark)
  intro a
  by_cases e : a = 0 <;> simp [beginAt,e,showAt,init]
end Period

end
theorem crossover (M s D tail : ℕ) (m : 1 ≤ M) (hs : s ≤ D) :
    1 + (M-1)*s + tail < 1 + (D-s) + tail ↔ M*s < D := by
  have e : (M-1)*s + s = M*s := by
    rw [← Nat.succ_mul, show (M-1).succ = M by omega]
  omega

def pairWidth (s D : ℕ) := max (1 + D + 2*s) (1 + 2*(D-s))

theorem optimum (s k : ℕ) (hs : s ≤ 4*k) :
    pairWidth s (4*k) = 1 + 6*k + 2*Nat.dist s k := by
  unfold pairWidth Nat.dist
  omega

end DeepThought.RecordSchedule
