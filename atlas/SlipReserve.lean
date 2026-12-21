import SlipOdds
namespace DeepThought.SlipReserve
open SlipTransit SlipOdds Finset
open scoped Classical
noncomputable section

theorem extend {X Y : Type} [Fintype X] [Fintype Y] (i j : X ↪ Y) :
    ∃ p : Equiv.Perm Y, ∀ x, p (i x) = j x := by
  let a := Equiv.ofInjective i i.injective
  let b := Equiv.ofInjective j j.injective
  let e := a.symm.trans b
  let c : {y // y ∉ Set.range i} ≃ {y // y ∉ Set.range j} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_congr e])
  let s := Equiv.sumCompl (fun y => y ∈ Set.range i)
  let t := Equiv.sumCompl (fun y => y ∈ Set.range j)
  refine ⟨s.symm.trans ((Equiv.sumCongr e c).trans t),?_⟩
  intro x
  change t ((Equiv.sumCongr e c) (s.symm (s (Sum.inl (a x))))) = _
  rw [Equiv.symm_apply_apply]
  change j (a.symm (a x)) = _
  rw [Equiv.symm_apply_apply]

variable {X M : Type} [Fintype X] [Fintype M]

def succeeds (good : Finset X) (allowed : Finset M) (p : Equiv.Perm (X × M)) :=
  ∀ x m, m ∈ allowed → (p (x,m)).1 ∈ good

theorem capacity (good : Finset X) (allowed : Finset M) :
    (∃ p, succeeds good allowed p) ↔
      Fintype.card X * allowed.card ≤ good.card * Fintype.card M := by
  let i : (X × ↥allowed) ↪ (X × M) :=
    ⟨fun z => (z.1,z.2.val),by
      intro a b h
      exact Prod.ext (congrArg (@Prod.fst X M) h) (Subtype.ext (congrArg (@Prod.snd X M) h))⟩
  let j : (↥good × M) ↪ (X × M) :=
    ⟨fun z => (z.1.val,z.2),by
      intro a b h
      exact Prod.ext (Subtype.ext (congrArg (@Prod.fst X M) h)) (congrArg (@Prod.snd X M) h)⟩
  rw [← Fintype.card_coe,← Fintype.card_coe,← Fintype.card_prod,← Fintype.card_prod]
  constructor
  · rintro ⟨p,h⟩
    let g : X × ↥allowed → ↥good × M :=
      fun z => (⟨(p (i z)).1,h z.1 z.2 z.2.property⟩,(p (i z)).2)
    apply Fintype.card_le_of_injective g
    intro a b e
    exact i.injective (p.injective (congrArg j e))
  · intro h
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h
    obtain ⟨p,hp⟩ := extend i (g.trans j)
    refine ⟨p,?_⟩
    intro x m hm
    let z : X × ↥allowed := (x,⟨m,hm⟩)
    change (p (i z)).1 ∈ good
    rw [hp]
    exact (g z).1.property

variable (f : ℕ → ℕ) (d : ℕ) (u v : PathR)
abbrev Tail (n : ℕ) := Fin (n+1) → R

def fast (n : ℕ) := univ.filter fun z : Tail n =>
  path f d u (n+1) z (arrival f d n) ≠ path f d v (n+1) z (arrival f d n)

theorem size (h : valid f) (hd : d ≤ 1) (src : mark (u d) ≠ mark (v d)) (n : ℕ) :
    (fast f d u v n).card = 14 * 8^n := by
  rw [← endpoint_count f d h hd u v src n]
  have flip (a b : R) : changed a b = if a ≠ b then 1 else 0 := by
    by_cases e : a=b <;> simp [changed,e]
  simp only [fast,countAt,flip,Finset.sum_boole,Nat.cast_id]

theorem budget (h : valid f) (hd : d ≤ 1) (src : mark (u d) ≠ mark (v d))
    (n : ℕ) (allowed : Finset M) :
    (∃ p, succeeds (fast f d u v n) allowed p) ↔
      7^n * allowed.card ≤ 4^n * Fintype.card M := by
  rw [capacity,size f d u v h hd src]
  have sz : Fintype.card (Tail n) = 14^(n+1) := by simp [Tail,R,SlipRotor.Phase]
  rw [sz,pow_succ,show (14:ℕ)^n = 2^n*7^n by rw [← mul_pow]; rfl,
    show (8:ℕ)^n = 2^n*4^n by rw [← mul_pow]; rfl]
  rw [show 2^n*7^n*14*allowed.card = (14*2^n)*(7^n*allowed.card) by ring,
    show 14*(2^n*4^n)*Fintype.card M = (14*2^n)*(4^n*Fintype.card M) by ring]
  exact Nat.mul_le_mul_left_iff (by positivity)

theorem bits (h : valid f) (hd : d ≤ 1) (src : mark (u d) ≠ mark (v d))
    (n k : ℕ) (blank : Fin k → Bool) :
    (∃ p, succeeds (fast f d u v n) {blank} p) ↔ 7^n ≤ 4^n * 2^k := by
  rw [budget f d u v h hd src]
  simp

set_option exponentiation.threshold 512 in
theorem long_chain (h : valid f) (hd : d ≤ 1) (src : mark (u d) ≠ mark (v d))
    (k : ℕ) (blank : Fin k → Bool) :
    (∃ p, succeeds (fast f d u v 300) {blank} p) ↔ 243 ≤ k := by
  rw [bits f d u v h hd src]
  constructor
  · intro e
    by_contra! b
    have a := Nat.pow_le_pow_right (n:=2) (by decide) (show k ≤ 242 by omega)
    exact (by decide : ¬ (7:ℕ)^300 ≤ 4^300 * 2^242) (e.trans (Nat.mul_le_mul_left _ a))
  · intro e
    exact le_trans (by decide : (7:ℕ)^300 ≤ 4^300 * 2^243)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) e))

theorem unchanged (good : Finset X) (p : Equiv.Perm X) :
    (univ.filter fun x => p x ∈ good).card = good.card := by
  have e : (univ.filter fun x => p x ∈ good).image p = good := by
    ext y
    simp only [mem_image,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨x,h,eq⟩ => eq ▸ h,fun h => ⟨p.symm y,by simpa,p.apply_symm_apply y⟩⟩
  rw [← card_image_of_injective _ p.injective,e]

theorem waiting (good : Finset X) (T : ℕ) (p : Fin T → Equiv.Perm X)
    (hits : ∀ x, ∃ t, p t x ∈ good) :
    Fintype.card X ≤ T * good.card := by
  let s := fun t => univ.filter fun x => p t x ∈ good
  have cover : univ.biUnion s = univ := by
    ext x
    simpa [s] using hits x
  have b := card_biUnion_le (s:=univ) (t:=s)
  rw [cover,card_univ] at b
  simpa [s,unchanged] using b
theorem fixed_memory (good : Finset X) (allowed : Finset M) (ne : allowed.Nonempty)
    (p : Equiv.Perm (X × M)) (ok : succeeds good allowed p)
    (reuse : ∀ x m, m ∈ allowed → (p (x,m)).2 ∈ allowed) :
    good = univ := by
  let g : X × ↥allowed → ↥good × ↥allowed := fun z =>
    (⟨(p (z.1,z.2)).1,ok z.1 _ z.2.property⟩,⟨(p (z.1,z.2)).2,reuse z.1 _ z.2.property⟩)
  have inj : Function.Injective g := by
    intro a b h
    have e : p (a.1,a.2.val) = p (b.1,b.2.val) :=
      congrArg (fun z : ↥good × ↥allowed => (z.1.val,z.2.val)) h
    obtain ⟨x,y⟩ := Prod.mk.inj (p.injective e)
    exact Prod.ext x (Subtype.ext y)
  have le := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe] at le
  exact eq_univ_of_card good (Nat.le_antisymm (card_le_univ good)
    ((Nat.mul_le_mul_right_iff (card_pos.mpr ne)).mp le))
end
end DeepThought.SlipReserve
