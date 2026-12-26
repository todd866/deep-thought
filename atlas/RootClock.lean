import OverlapClock
namespace DeepThought.RootClock
open Function DeepThought.JitterWidth DeepThought.OverlapClock DeepThought.BlindWriter
open scoped Fin.CommRing
variable {q k w p : ℕ}

theorem full (hw : w = k*(q+1)) (s : Fin (q+1)) : (tick (q+1))^[w] s = s := by
  have e : IsPeriodicPt (tick (q+1)) (q+1) s := full_tick s
  exact isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_trans e.minimalPeriod_dvd
    (hw.symm ▸ dvd_mul_left (q+1) k : q+1 ∣ w))

theorem middle (hq : 3 ≤ q) (hw : w = k*(q+1)) (a d : ℕ) (ha : a < w)
    (bound : d+(a+d)/q < q+1) :
    (mid (short q) (tick (q+1)) w ((short q)^[d] 0) a).val = d+(a+d)/q := by
  let j := (a+d)/q
  let r := (a+d)%q
  have hr : r < q := Nat.mod_lt _ (by omega)
  have dec : r+q*j = a+d := Nat.mod_add_div _ _
  have per : IsPeriodicPt (short q) q 0 := loop hq
  have rep : (short q)^[q*j] 0 = 0 :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_trans per.minimalPeriod_dvd (dvd_mul_right _ _))
  have eq : r+(w-a)+(q+1)*j = d+j+k*(q+1) := by
    rw [add_mul,one_mul,← hw]
    omega
  have cast := congrArg (fun n : ℕ => (↑n : Fin (q+1))) eq
  simp only [Nat.cast_add, Nat.cast_mul] at cast
  have nz' : (↑q : Fin (q+1))+1 = 0 := by simp
  simp only [Nat.cast_one,nz',zero_mul,mul_zero,add_zero] at cast
  rw [mid,← iterate_add_apply,← dec,iterate_add_apply,rep,at_zero _ hr,ticks,cast,
    ← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt bound,dec]

theorem readout (hk : 0 < k) (hq : q = 2*k+1) (hw : w = k*(q+1))
    (hp : q ∣ p) (fit : w+w-1 ≤ p) (a b t : ℕ) (ha : a < w) (hb : b < w) :
    advance (short q) (tick (q+1)) w a t 0 ≠
    advance (short q) (tick (q+1)) w b t
      (advance (short q) (tick (q+1)) w a p 0) := by
  have h : 3 ≤ q := by omega
  have per : IsPeriodicPt (short q) q 0 := loop h
  have ar : w = k*q+k := by rw [hw,mul_add,mul_one]
  have e : advance (short q) (tick (q+1)) w a p 0 = (short q)^[k+1] 0 := by
    rw [finish (full hw) _ _ _ (by omega)]
    apply (short q).injective.iterate w
    rw [← iterate_add_apply,Nat.add_sub_of_le (by omega : w ≤ p),← iterate_add_apply,
        show w+(k+1) = (k+1)*q by rw [add_mul,one_mul]; omega]
    exact (show (short q)^[p] 0 = 0 from isPeriodicPt_iff_minimalPeriod_dvd.mpr
      (dvd_trans per.minimalPeriod_dvd hp)).trans
      (show (short q)^[(k+1)*q] 0 = 0 from isPeriodicPt_iff_minimalPeriod_dvd.mpr
      (dvd_trans per.minimalPeriod_dvd (dvd_mul_left _ _))).symm
  rw [e]
  refine all_phases (full hw) ?_ ?_ a b t ha hb
  · rw [at_zero _ (by omega)]
    intro he
    have z := congrArg Fin.val he
    rw [Fin.val_zero,Fin.val_natCast,Nat.mod_eq_of_lt (by omega : k+1 < q+1)] at z
    omega
  · intro i j hi hj he
    have lim (n : ℕ) (hn : n < w+k+1) : n/q < k+1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega),add_mul,one_mul]
      omega
    have l := lim (i+0) (by omega)
    have r := lim (j+(k+1)) (by omega)
    have left := middle h hw i 0 hi (by omega)
    rw [iterate_zero_apply,he,middle h hw j (k+1) hj (by omega)] at left
    have nonneg := Nat.zero_le ((j+(k+1))/q)
    omega

theorem window {n : ℕ} (hn : 0 < n) (small : n < w+w) :
    ∃ L, w ≤ L ∧ L < w+w ∧ n ∣ L := by
  by_cases h : w ≤ n
  · exact ⟨n,h,small,dvd_refl _⟩
  have r := Nat.mod_lt (w-1) hn
  have e := Nat.mod_add_div (w-1) n
  refine ⟨n*((w-1)/n+1),?_,?_,dvd_mul_right _ _⟩ <;> rw [mul_add,mul_one] <;> omega

theorem late_floor {S : Type} [Fintype S] (u v : Equiv.Perm S) (s : S)
    (hw : 0 < w) (hp : w+w-1 ≤ p) (lock : ∀ r, 0 < r → r ≤ Fintype.card S → r ∣ p)
    (ok : ∀ b < w, advance u v w b w (advance u v w (w-1) p s) ≠ advance u v w (w-1) w s) :
    w+w ≤ Fintype.card S * (Fintype.card S-1) := by
  let N := Fintype.card S
  let z := u^[w-1] s
  let y := v^[w] z
  let i := minimalPeriod u y
  let j := minimalPeriod v y
  have hi : 0 < i := period_pos u y
  have hj : 0 < j := period_pos v y
  have bi : i ≤ N := minimalPeriod_le_card
  have bj : j ≤ N := minimalPeriod_le_card
  by_contra! bad
  obtain ⟨n,hn,small,di,dj⟩ : ∃ n, 0 < n ∧ n < w+w ∧ i ∣ n ∧ j ∣ n := by
    by_cases e : i = j
    · by_cases f : N = 1
      · exact ⟨i,hi,by omega,dvd_refl _,dvd_of_eq e.symm⟩
      have h : N ≤ N*(N-1) := Nat.le_mul_of_pos_right N (by omega)
      exact ⟨i,hi,by unfold N at *; omega,dvd_refl _,dvd_of_eq e.symm⟩
    have bound : i*j ≤ N*(N-1) := by
      by_cases l : j < N
      · exact Nat.mul_le_mul bi (by omega)
      rw [mul_comm i j]
      exact Nat.mul_le_mul bj (by omega)
    exact ⟨i*j,Nat.mul_pos hi hj,lt_of_le_of_lt bound bad,dvd_mul_right _ _,dvd_mul_left _ _⟩
  obtain ⟨L,lo,high,dL⟩ := window hn small
  have eu : u^[L] y = y := isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_trans di dL)
  have ev : v^[L] y = y := isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_trans dj dL)
  let b := w+w-1-L
  have hb : b < w := by unfold b; omega
  have back : u^[b] (u^[p-(w-1+w)] y) = y := by
    apply u.injective.iterate L
    rw [← iterate_add_apply,← iterate_add_apply,
      show L+b+(p-(w-1+w)) = p by unfold b; omega,eu,silence u y lock]
  have f : advance u v w (w-1) p s = u^[p-(w-1+w)] y := by
    rw [advance,min_eq_left (by omega : w ≤ p-(w-1)),min_eq_left (by omega : w-1 ≤ p)]
  have atW (x : S) (a : ℕ) (ha : a < w) :
      advance u v w a w x = v^[w-a] (u^[a] x) := by
    rw [advance,Nat.sub_eq_zero_of_le (by omega : w ≤ a+w),iterate_zero_apply,
        min_eq_right (by omega : w-a ≤ w),min_eq_left ha.le]
  apply ok b hb
  rw [f,atW _ b hb,back,atW _ (w-1) (by omega)]
  change v^[w-b] (v^[w] z) = v^[w-(w-1)] z
  rw [← iterate_add_apply,show w-b+w = L+(w-(w-1)) by unfold b; omega,iterate_add_apply]
  apply v.injective.iterate (w-1)
  rw [← iterate_add_apply,← iterate_add_apply,show w-1+L+(w-(w-1))=L+w by omega,
    ← iterate_add_apply,show w-1+(w-(w-1))=w by omega,iterate_add_apply]
  exact ev

theorem optimal {N : ℕ} (hk : 0 < k) (hw : w = k*(2*k+2))
    (bound : w+w ≤ N*(N-1)) : 2*k+2 ≤ N := by
  by_contra! h
  have e : N*(N-1) ≤ (2*k+1)*(2*k) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end DeepThought.RootClock
