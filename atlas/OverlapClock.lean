import OrderCost
namespace DeepThought.OverlapClock
open Function DeepThought.JitterWidth

variable {S : Type} {u v : Equiv.Perm S} {w : ℕ}

-- Once a full burst acts as identity, a completed burst can slide forward
-- through silence and one not yet started can slide back to the present.
def mid (u v : Equiv.Perm S) (w : ℕ) (s : S) (a : ℕ) :=
  v^[w-a] (u^[a] s)

theorem finish (full : ∀ s, v^[w] s = s) (s : S) (a t : ℕ) (done : a+w ≤ t) :
    advance u v w a t s = u^[t-w] s := by
  rw [advance, min_eq_left (by omega : w ≤ t-a), full, min_eq_left (by omega : a ≤ t),
    ← iterate_add_apply, show t-(a+w)+a=t-w by omega]

theorem slide (full : ∀ s, v^[w] s = s) (s : S) (a t : ℕ) (ha : a < w) (ht : t < w+w) :
    ∃ b < w, v^[w] (advance u v w a t s) = v^[t] (mid u v w s b) := by
  by_cases future : t < a
  · refine ⟨t,by omega,?_⟩
    rw [advance, Nat.sub_eq_zero_of_le (by omega : t ≤ a+w), Nat.sub_eq_zero_of_le future.le,
      Nat.min_zero, min_eq_right future.le,iterate_zero_apply,iterate_zero_apply,
      mid,← iterate_add_apply, Nat.add_sub_of_le (by omega : t ≤ w)]
  by_cases past : a+w ≤ t
  · refine ⟨t-w,by omega,?_⟩
    rw [finish full _ _ _ past, mid, ← iterate_add_apply,
      show t+(w-(t-w))=w+w by omega, iterate_add_apply, full, full]
  · refine ⟨a,ha,?_⟩
    rw [advance,Nat.sub_eq_zero_of_le (by omega : t ≤ a+w),iterate_zero_apply,
      min_eq_right (by omega : t-a ≤ w), min_eq_left (by omega : a ≤ t),
      mid,← iterate_add_apply,← iterate_add_apply,show w+(t-a)=t+(w-a) by omega]

theorem all_phases (full : ∀ s, v^[w] s = s) {x y : S} (ne : x ≠ y)
    (sep : ∀ a b, a < w → b < w → mid u v w x a ≠ mid u v w y b)
    (a b t : ℕ) (ha : a < w) (hb : b < w) :
    advance u v w a t x ≠ advance u v w b t y := by
  by_cases ht : t < w+w
  · obtain ⟨i,hi,e⟩ := slide (u:=u) full x a t ha ht
    obtain ⟨j,hj,f⟩ := slide (u:=u) full y b t hb ht
    intro h
    rw [h,f] at e
    exact sep i j hi hj ((v.injective.iterate _) e.symm)
  · rw [finish full _ _ _ (by omega),finish full _ _ _ (by omega)]
    exact (u.injective.iterate _).ne ne

open scoped Fin.CommRing
variable {q : ℕ}

def go (q : ℕ) (x : Fin (q+1)) : Fin (q+1) :=
  ⟨if x.val = q then q else if x.val+1 = q then 0 else x.val+1, by split_ifs <;> omega⟩

noncomputable def short (q : ℕ) : Equiv.Perm (Fin (q+1)) :=
  Equiv.ofBijective (go q) (Finite.injective_iff_bijective.mp (by
    intro x y e
    apply Fin.ext
    have h := congrArg Fin.val e
    simp only [go] at h
    split_ifs at h <;> omega))

theorem full_tick (s : Fin (q+1)) : (tick (q+1))^[q+1] s = s := by
  rw [ticks]
  have e : (↑(q+1 : ℕ) : Fin (q+1)) = 0 := by
    apply Fin.ext
    rw [Fin.val_natCast, Nat.mod_self]; rfl
  rw [e,add_zero]

theorem at_zero (a : ℕ) (ha : a < q) :
    (short q)^[a] 0 = (↑a : Fin (q+1)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [iterate_succ_apply',ih (by omega)]
    apply Fin.ext
    change (go q _).val = _
    simp only [go, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : a < q+1),
      Nat.mod_eq_of_lt (by omega : a+1 < q+1)]
    split_ifs <;> omega

def last (q : ℕ) : Fin (q+1) := ⟨q-1, by omega⟩

theorem edge (hq : 3 ≤ q) : short q (last q) = 0 := by
  apply Fin.ext
  change (go q (last q)).val = 0
  simp only [go,last,show q-1 ≠ q by omega,show q-1+1=q by omega,ite_false,ite_true]

theorem at_edge (hq : 3 ≤ q) : (short q)^[q-1] 0 = last q := by
  rw [at_zero _ (by omega)]
  apply Fin.ext
  rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : q-1 < q+1)]
  rfl

theorem loop (hq : 3 ≤ q) : (short q)^[q] 0 = 0 := by
  have e := edge hq
  rw [← at_edge hq, ← iterate_succ_apply' (short q), show (q-1).succ = q by omega] at e
  exact e

theorem middle_zero (hq : 3 ≤ q) (a : ℕ) (ha : a < q+1) :
    mid (short q) (tick (q+1)) (q+1) 0 a = if a = q then 1 else 0 := by
  unfold mid
  by_cases e : a = q
  · subst a
    rw [loop hq, show q+1-q=1 by omega, ticks]
    simp
  · rw [at_zero a (by omega), ite_eq_right e]
    have u : (↑a : Fin (q+1)) = (tick (q+1))^[a] 0 := by rw [ticks,zero_add]
    rw [u,← iterate_add_apply, Nat.sub_add_cancel ha.le,full_tick]

theorem middle_last (hq : 3 ≤ q) (a : ℕ) (ha : a < q+1) :
    mid (short q) (tick (q+1)) (q+1) (last q) a =
      if a = 0 then last q else ⟨q, by omega⟩ := by
  unfold mid
  cases a with
  | zero => simp [full_tick]
  | succ a =>
    rw [iterate_succ_apply (short q),edge hq,at_zero a (by omega),
        ticks, ← Nat.cast_add,show a+(q+1-(a+1))=q by omega]
    apply Fin.ext
    rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : q < q+1)]
    rfl

theorem second_start (hq : 3 ≤ q) (p : ℕ) (hp : q ∣ p) (fit : q+(q+1) ≤ p)
    (a : ℕ) (ha : a ≤ q) :
    advance (short q) (tick (q+1)) (q+1) a p 0 = last q := by
  rw [finish full_tick _ _ _ (by omega)]
  apply (short q).injective.iterate (q+1)
  rw [← iterate_add_apply, Nat.add_sub_of_le (by omega : q+1 ≤ p),
      iterate_succ_apply, edge hq,loop hq]
  have e : IsPeriodicPt (short q) q 0 := loop hq
  exact isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_trans e.minimalPeriod_dvd hp)

theorem two_laps (hq : 3 ≤ q) (a b t : ℕ) (ha : a ≤ q) (hb : b ≤ q) :
    advance (short q) (tick (q+1)) (q+1) a t 0 ≠
    advance (short q) (tick (q+1)) (q+1) b t (last q) := by
  refine all_phases full_tick ?_ ?_ a b t (by omega) (by omega)
  · intro e
    have h := congrArg Fin.val e
    change 0 = q-1 at h
    omega
  · intro i j hi hj e
    rw [middle_zero hq i hi, middle_last hq j hj] at e
    have h := congrArg Fin.val e
    have one : (1 : Fin (q+1)).val = 1 := by
      change 1 % (q+1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    split_ifs at h <;> simp only [one,last,Fin.val_zero] at h <;> omega

open DeepThought.OrderCost

theorem independent_offsets (hq : 3 ≤ q) (p : ℕ) (hp : q ∣ p) (fit : q+(q+1) ≤ p)
    (a b t : ℕ) (ha : a ≤ q) (hb : b ≤ q) :
    advance (short q) (tick (q+1)) (q+1) a t 0 ≠
    advance (short q) (tick (q+1)) (q+1) b t
      (advance (short q) (tick (q+1)) (q+1) a p 0) := by
  rw [second_start hq p hp fit a ha]
  exact two_laps hq a b t ha hb

theorem commuting_floor [Fintype S] {p : ℕ} (fit : q+(q+1) ≤ p)
    (lock : ∀ r, 0 < r → r < 2*(q+1) → r ∣ p)
    (comm : ∀ y, v (u y) = u (v y)) (s : S)
    (ok : Resolves u v s p (q+1) q 2) : 2*(q+1) ≤ Fintype.card S := by
  by_contra! small
  have off (y : S) : u^[p] y = y := by
    apply silence
    exact fun r hr le => lock r hr (lt_of_le_of_lt le small)
  exact (not_le.mpr small) (order_cost comm fit (by omega) off s (by decide) ok)

end DeepThought.OverlapClock
