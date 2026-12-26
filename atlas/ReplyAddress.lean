import SyncCounter
namespace DeepThought.ReplyAddress
open scoped Classical
open Finset
noncomputable section
variable {P S T : Type} {d : ℕ}

structure Machine (P S T : Type) (d : ℕ) where
  R : List P → Finset S
  start : (R []).Nonempty
  W : P → Equiv.Perm S
  read : S → P
  tag : List P → P → List P → T
  D : P → T → Equiv.Perm S
  push : ∀ q : List P, q.length < d → ∀ a s, s ∈ R q →
    W a s ∈ R (a::q) ∧ read (W a s) = a
  pop : ∀ l r : List P, l.length + r.length < d → ∀ a s, s ∈ R (l ++ a::r) →
    D a (tag l a r) s ∈ R (l ++ r)

variable (M : Machine P S T d)

theorem fill (q : List P) (h : q.length ≤ d) : (M.R q).card = (M.R []).card := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    have t : q.length < d := by simpa using h
    rw [← ih t.le]
    exact le_antisymm (card_le_card_of_injOn (M.D a (M.tag [] a q))
      (fun s hs => M.pop [] q (by simpa using t) a s hs)
      (M.D _ _).injective.injOn)
      (card_le_card_of_injOn (M.W a) (fun s hs => (M.push q t a s hs).1)
      (M.W _).injective.injOn)

theorem undo (q : List P) (h : q.length < d) (a : P) (s : S)
    (hs : s ∈ M.R (a::q)) : (M.W a).symm s ∈ M.R q ∧ M.read s = a := by
  have e : (M.R q).image (M.W a) = M.R (a::q) := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun u hu => (M.push q h a u hu).1
    · rw [card_image_of_injective _ (M.W a).injective, fill M _ h.le,
        fill M (a::q) (by simpa using h)]
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (e.symm ▸ hs : s ∈ (M.R q).image (M.W a))
  exact ⟨by simpa, (M.push q h a u hu).2⟩

theorem separate (q r : List P) (h : q.length ≤ d) (e : q.length = r.length)
    (s : S) (u : s ∈ M.R q) (v : s ∈ M.R r) : q = r := by
  induction q generalizing r s with
  | nil => simpa using e.symm
  | cons a q ih =>
    cases r with
    | nil => simp at e
    | cons b r =>
      simp only [List.length_cons, Nat.succ.injEq] at h e
      obtain ⟨p,g⟩ := undo M q h a s u
      obtain ⟨t,f⟩ := undo M r (by omega) b s v
      have eq := g.symm.trans f
      clear f
      subst b
      exact congrArg (List.cons a) (ih r (by omega) e _ p t)

include M in
theorem states [Fintype S] [Fintype P] : Fintype.card P ^ d ≤ Fintype.card S := by
  have h (q : Fin d → P) : (M.R (List.ofFn q)).Nonempty := by
    rw [← card_pos, fill M _ (by simp)]
    exact card_pos.mpr M.start
  choose g hg using h
  have inj : Function.Injective g := by
    intro q r e
    have t := hg q
    rw [e] at t
    exact List.ofFn_injective (separate M _ _ (by simp) (by simp) _ t (hg r))
  simpa using Fintype.card_le_of_injective g inj

theorem back (l r : List P) (h : l.length + r.length < d) (a : P)
    (s : S) (hs : s ∈ M.R (l ++ r)) :
    (M.D a (M.tag l a r)).symm s ∈ M.R (l ++ a::r) := by
  have e : (M.R (l ++ a::r)).image (M.D a (M.tag l a r)) = M.R (l ++ r) := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun u hu => M.pop l r h a u hu
    · rw [card_image_of_injective _ (M.D _ _).injective,
        fill M (l ++ r) (by simpa using h.le), fill M (l ++ a::r) (by simp; omega)]
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (e.symm ▸ hs : s ∈ (M.R (l ++ a::r)).image (M.D _ _))
  simpa

include M in
theorem tags [Fintype T] (a b : P) (ne : a ≠ b) : d ≤ Fintype.card T := by
  by_cases hd : d = 0
  · simp [hd]
  let L := fun i : Fin d => List.replicate i.val b
  let R := fun i : Fin d => List.replicate (d-1-i.val) b
  have len (i : Fin d) : (L i).length + (R i).length = d-1 := by simp [L,R]; omega
  have same (i : Fin d) : L i ++ R i = List.replicate (d-1) b := by
    unfold L R
    rw [← List.replicate_add, Nat.add_sub_of_le (by omega)]
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (M.R (List.replicate (d-1) b)).card by
    rw [fill M _ (by simp)]; exact card_pos.mpr M.start)
  have t (i : Fin d) := back M (L i) (R i) (by rw [len]; omega) a s
    (by rw [same]; exact hs)
  have idx (i : Fin d) : (L i ++ a::R i).idxOf a = i.val := by
    rw [List.idxOf_append_of_notMem (by simp [L, ne])]
    simp [L]
  have inj : Function.Injective (fun i => M.tag (L i) a (R i)) := by
    intro i j e
    have u := t i
    change M.tag (L i) a (R i) = M.tag (L j) a (R j) at e
    rw [e] at u
    have z (p : Fin d) : (L p ++ a::R p).length = d := by
      simp only [List.length_append, List.length_cons]
      have := len p
      omega
    have w := separate M (L i ++ a::R i) (L j ++ a::R j) (z i).le
      ((z i).trans (z j).symm) _ u (t j)
    exact Fin.ext (by rw [← idx i, w, idx])
  simpa using Fintype.card_le_of_injective _ inj

def pad (d : ℕ) (blank : P) (q : List P) : List.Vector P d :=
  if h : q.length ≤ d then
    ⟨q ++ List.replicate (d-q.length) blank, by simp; omega⟩
  else ⟨List.replicate d blank, by simp⟩

theorem padded (b : P) (q : List P) (h : q.length ≤ d) :
    (pad d b q).toList = q ++ List.replicate (d-q.length) b := by simp [pad,h]

theorem remove [Fintype P] (b a : P) (i : Fin d) :
    ∃ f : Equiv.Perm (List.Vector P d), ∀ l r : List P, l.length = i.val →
      l.length + r.length < d → f (pad d b (l ++ a::r)) = pad d b (l ++ r) := by
  let _ : Fintype (List.Vector P d) := Fintype.ofEquiv _ (Equiv.vectorEquivFin P d).symm
  let A := {z : List P × List P // z.1.length = i.val ∧ z.1.length+z.2.length < d}
  let src (z : A) := pad d b (z.val.1 ++ a::z.val.2)
  let dst (z : A) := pad d b (z.val.1 ++ z.val.2)
  let rest (z : A) := z.val.2 ++ List.replicate (d-(z.val.1.length+z.val.2.length+1)) b
  have e (z : A) : (src z).toList = z.val.1 ++ a::rest z := by
    have := z.property.2
    unfold src rest
    rw [padded _ _ (by simp; omega)]
    simp [Nat.add_assoc]
  have f (z : A) : (dst z).toList = (z.val.1 ++ rest z) ++ [b] := by
    have := z.property.2
    unfold dst rest
    rw [padded _ _ (by simp; omega), List.length_append,
      show d - (z.val.1.length + z.val.2.length) =
        d - (z.val.1.length + z.val.2.length + 1) + 1 by omega, List.replicate_succ']
    simp [List.append_assoc]
  have law (u v : A) : src u = src v ↔ dst u = dst v := by
    have len := u.property.1.trans v.property.1.symm
    rw [← List.Vector.toList_injective.eq_iff, ← List.Vector.toList_injective.eq_iff
      (a := dst u) (b := dst v), e, e, f, f]
    constructor
    · intro h
      obtain ⟨s,t⟩ := List.append_inj h len
      rw [s, (List.cons.inj t).2]
    · intro h
      obtain ⟨s,t⟩ := List.append_inj (List.append_cancel_right h) len
      rw [s,t]
  obtain ⟨g,hg⟩ := SyncCounter.extend src dst law
  exact ⟨g, fun l r hl hr => hg ⟨(l,r),hl,hr⟩⟩

theorem attain [Fintype P] (b : P) (hd : 0 < d) :
    Nonempty (Machine P (List.Vector P d) (Fin d) d) := by
  choose f hf using fun (a : P) (i : Fin d) => remove b a i
  let first : Fin d := ⟨0,hd⟩
  let tag (l : List P) (_ : P) (_ : List P) : Fin d :=
    if h : l.length < d then ⟨l.length,h⟩ else first
  refine ⟨fun q => {pad d b q}, by simp, fun a => (f a first).symm,
    fun s => s.toList.headD b, tag, f, ?_, ?_⟩
  · intro q h a s hs
    simp only [mem_singleton] at hs
    subst s
    have e : (f a first).symm (pad d b q) = pad d b (a::q) := by
      apply (f a first).injective
      rw [Equiv.apply_symm_apply]
      exact (hf a first [] q rfl (by simpa using h)).symm
    rw [e, padded _ _ (by simpa using h)]
    simp
  · intro l r h a s hs
    simp only [mem_singleton] at hs ⊢
    subst s
    exact hf a (tag l a r) l r (by simp [tag, show l.length < d by omega]) h

theorem sharp [Fintype P] (a b : P) (ne : a ≠ b) (hd : 0 < d) (m k : ℕ) :
    (∃ (U V : Type) (_u : Fintype U) (_v : Fintype V),
      Fintype.card U ≤ m ∧ Fintype.card V ≤ k ∧ Nonempty (Machine P U V d)) ↔
      Fintype.card P ^ d ≤ m ∧ d ≤ k := by
  constructor
  · rintro ⟨U,V,fu,fv,hu,hv,⟨mch⟩⟩
    let _ := fu
    let _ := fv
    exact ⟨(states mch).trans hu, (tags mch a b ne).trans hv⟩
  · rintro ⟨u,v⟩
    let _ : Fintype (List.Vector P d) := Fintype.ofEquiv _ (Equiv.vectorEquivFin P d).symm
    refine ⟨List.Vector P d, Fin d, inferInstance, inferInstance, ?_, by simpa, attain b hd⟩
    rw [Fintype.card_congr (Equiv.vectorEquivFin P d)]
    simpa

end
end DeepThought.ReplyAddress
