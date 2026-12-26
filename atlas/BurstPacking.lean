import JitterWidth
namespace DeepThought.BurstPacking
open DeepThought.JitterWidth Function Finset

variable {S : Type} [Fintype S] {m p : ℕ}

-- Each lap begins on the all-early orbit. At the first tick either control is possible.
def separate (u v : Equiv.Perm S) (x : Fin m → S) :=
  ∀ i j, ∀ a ∈ ({u (x i), v (x i)} : Set S),
    a ∈ ({u (x j), v (x j)} : Set S) → i = j

theorem packing (u v : Equiv.Perm S) (x : Fin m → S) (sep : separate u v x)
    (moves : ∀ i, v (v (x i)) ≠ u (u (x i)))
    (hm : 2 ≤ m) (chain : ∀ C : S → Prop, (∀ y z, v (v y) = u (u z) → (C y ↔ C z)) →
      ∀ i j, C (x i) ↔ C (x j)) :
    4*m < 3*Fintype.card S := by
  classical
  have inj : Injective x := by
    intro i j e
    exact sep i j (u (x i)) (by simp) (by simp [e])
  let A : Finset (Fin m) := univ.filter fun i => u (x i) = v (x i)
  let B := univ \ A
  have agree (i) (hi : i ∈ A) : u (x i) = v (x i) := (mem_filter.mp hi).2
  have unequal (i) (hi : i ∈ B) : u (x i) ≠ v (x i) := by
    simpa [A,B] using hi
  have gap : Disjoint (A.image x) (A.image (u ∘ x)) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,e⟩ := mem_image.mp hb
    change u (x j) = x i at e
    apply moves j
    rw [← agree j hj,e,agree i hi]
  have extra : Disjoint (univ.image (u ∘ x)) (B.image (v ∘ x)) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,e⟩ := mem_image.mp hb
    change v (x j) = u (x i) at e
    have ij := sep i j (u (x i)) (by simp) (by simp [← e])
    subst i
    exact unequal j hj e.symm
  have one := card_le_univ (A.image x ∪ A.image (u ∘ x))
  have two := card_le_univ (univ.image (u ∘ x) ∪ B.image (v ∘ x))
  rw [card_union_of_disjoint gap, card_image_of_injective _ inj,
      card_image_of_injective _ (u.injective.comp inj)] at one
  rw [card_union_of_disjoint extra, card_image_of_injective _ (u.injective.comp inj),
      card_image_of_injective _ (v.injective.comp inj), card_univ, Fintype.card_fin] at two
  have count : B.card + A.card = m := by
    rw [show B = univ \ A from rfl, card_sdiff_add_card_eq_card (subset_univ A),
        card_univ,Fintype.card_fin]
  by_contra! tight
  let G := A.image x
  have full : G ∪ A.image (u ∘ x) = univ := by
    apply eq_univ_of_card
    unfold G
    rw [card_union_of_disjoint gap, card_image_of_injective _ inj,
      card_image_of_injective _ (u.injective.comp inj)]
    omega
  have swap (w : Equiv.Perm S) (ew : ∀ i ∈ A, w (x i) = u (x i)) (y : S) :
      w y ∈ G ↔ y ∉ G := by
    have out : w y ∈ A.image (u ∘ x) ↔ y ∈ G := by
      simp only [G,mem_image,Function.comp_apply]
      constructor
      · rintro ⟨i,hi,e⟩
        exact ⟨i,hi,w.injective ((ew i hi).trans e)⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨i,hi,(ew i hi).symm⟩
    constructor
    · exact fun g z => disjoint_left.mp gap g (out.mpr z)
    · intro z
      have a : w y ∈ G ∪ A.image (u ∘ x) := by rw [full]; simp
      exact (mem_union.mp a).resolve_right (fun e => z (out.mp e))
  have su := swap u (by intros; rfl)
  have sv := swap v (fun i hi => (agree i hi).symm)
  have same := chain (fun y => y ∈ G) (by
    intro y z e
    have w : v (v y) ∈ G ↔ u (u z) ∈ G := by rw [e]
    simpa only [sv,su,not_not] using w)
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨l,hl,e⟩ := mem_image.mp ((same i j).mp (mem_image_of_mem x hi))
  have lj := inj e
  subst l
  exact unequal j hj (agree j hl)

theorem lower (u v : Equiv.Perm S) (s : S) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (lock : ∀ r, 0 < r → r ≤ Fintype.card S → r ∣ p)
    (sep : separate u v (fun i : Fin m => (advance u v 2 0 p)^[i.val] s)) :
    4*m < 3*Fintype.card S := by
  let f := advance u v 2 0 p
  have formula (a : S) : f a = u^[p-2] (v (v a)) := by
    simp [f,advance,min_eq_left hp,iterate_succ_apply']
  have fi : Injective f := by
    intro a b e
    rw [formula,formula] at e
    exact v.injective (v.injective ((u.injective.iterate _) e))
  refine packing u v _ sep ?_ hm ?_
  intro i bad
  let a := f^[i.val] s
  have fixed : f a = a := by
    rw [formula, show v (v a) = u (u a) from bad]
    change u^[p-2] (u^[2] a) = a
    rw [← iterate_add_apply,Nat.sub_add_cancel hp,silence u _ lock]
  have first : f s = s := by
    apply fi.iterate i.val
    rw [← iterate_succ_apply, iterate_succ_apply']
    exact fixed
  have eq := sep ⟨0,by omega⟩ ⟨1,by omega⟩ (u s) (by simp)
    (by change u s ∈ ({u (f s), v (f s)} : Set S); simp [first])
  have := congrArg Fin.val eq
  contradiction
  · intro C inv i j
    have same (t : ℕ) : C (f^[t] s) ↔ C s := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [iterate_succ_apply']
        refine Iff.trans (Iff.symm (inv _ _ ?_)) ih
        rw [formula]
        change _ = u^[2] (u^[p-2] _)
        rw [← iterate_add_apply, Nat.add_sub_of_le hp,silence u _ lock]
    exact (same i.val).trans (same j.val).symm

def quiet : Equiv.Perm (Fin 6) where
  toFun := ![0,2,3,4,5,1]
  invFun := ![0,5,1,2,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def high : Equiv.Perm (Fin 6) where
  toFun := ![1,0,3,2,5,4]
  invFun := ![1,0,3,2,5,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def beginLap : Fin 4 → Fin 6 := ![1,4,2,5]

theorem later (s : Fin 6) (a t : ℕ) (ha : a ≤ 1) (ht : 3 ≤ t) :
    advance quiet high 2 a t s = quiet^[t-2] s := by
  have inv (x : Fin 6) : high^[2] x = x := by fin_cases x <;> rfl
  rw [advance, min_eq_left (by omega : 2 ≤ t-a), inv, min_eq_left (by omega : a ≤ t),
      ← iterate_add_apply,show t-(a+2)+a=t-2 by omega]

theorem next_lap (a : ℕ) (ha : a ≤ 1) (j : Fin 3) :
    advance quiet high 2 a 60 (beginLap j.castSucc) = beginLap j.succ := by
  rw [later _ _ _ ha (by decide)]
  have cyc (s : Fin 6) : quiet^[5] s = s := by fin_cases s <;> rfl
  have short (s : Fin 6) (n : ℕ) : quiet^[3+5*n] s = quiet^[3] s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,← Nat.add_assoc,iterate_add_apply,cyc,ih]
  rw [show 60-2 = 3+5*11 by decide,short]
  fin_cases j <;> rfl

set_option maxHeartbeats 1500000 in
theorem early_check : ∀ (t : Fin 3) (a b : Fin 2) (i j : Fin 4),
    advance quiet high 2 a.val t.val (beginLap i) =
    advance quiet high 2 b.val t.val (beginLap j) → i = j := by decide +kernel

theorem distinguish (a b : Fin 2) (i j : Fin 4) (t : ℕ)
    (e : advance quiet high 2 a.val t (beginLap i) =
      advance quiet high 2 b.val t (beginLap j)) : i = j := by
  by_cases h : 3 ≤ t
  · rw [later _ _ _ (by omega) h,later _ _ _ (by omega) h] at e
    have inj : ∀ x y, beginLap x = beginLap y → x = y := by decide +kernel
    exact inj _ _ ((quiet.injective.iterate _) e)
  · exact early_check ⟨t,by omega⟩ a b i j e

-- Even schedules with all prior laps early must be distinguished at phase one.
theorem sixty_bound (u v : Equiv.Perm S) (s : S) (hm : 2 ≤ m) (small : Fintype.card S ≤ 6)
    (correct : ∀ (i j : Fin m) (a b : Fin 2),
      advance u v 2 a.val 1 ((advance u v 2 0 60)^[i.val] s) =
      advance u v 2 b.val 1 ((advance u v 2 0 60)^[j.val] s) → i = j) :
    4*m < 3*Fintype.card S := by
  apply lower u v s hm (by decide : 2 ≤ 60)
  · intro r hr le
    have lim := le.trans small
    interval_cases r <;> decide
  · intro i j a hi hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with e|e <;> rcases hj with f|f
    · exact correct i j 1 1 (e.symm.trans f)
    · exact correct i j 1 0 (e.symm.trans f)
    · exact correct i j 0 1 (e.symm.trans f)
    · exact correct i j 0 0 (e.symm.trans f)

def record (offset : ℕ → Fin 2) : ℕ → Fin 6
  | 0 => 1
  | i+1 => advance quiet high 2 (offset i).val 60 (record offset i)

theorem orbit (a : ℕ → Fin 2) (i : ℕ) (hi : i < 4) : record a i = beginLap ⟨i,hi⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [record, ih (by omega)]
    exact next_lap _ (by omega) ⟨i,by omega⟩

theorem robust_four (a b : ℕ → Fin 2) (i j : ℕ) (hi : i < 4) (hj : j < 4) (t : ℕ)
    (e : advance quiet high 2 (a i).val t (record a i) =
         advance quiet high 2 (b j).val t (record b j)) : i = j := by
  rw [orbit a i hi, orbit b j hj] at e
  exact congrArg Fin.val (distinguish _ _ _ _ t e)

end DeepThought.BurstPacking
