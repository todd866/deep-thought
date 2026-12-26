import RootClock
namespace DeepThought.LapCue
open Function DeepThought.JitterWidth DeepThought.BlindWriter
variable {S : Type} {w p d m q k : ℕ}

-- Only the earliest first pulse and latest second pulse are needed.
def Boundary (u v : Equiv.Perm S) (x : S) (w p d : ℕ) :=
  ∀ i < p, ∀ j < p, i%d = j%d →
    advance u v w 0 i x ≠ advance u v w (w-1) j (advance u v w 0 p x)

theorem span (u v : Equiv.Perm S) (x : S) (hw : 0 < w) (fit : w < p)
    (hd : d ∣ p) (ok : Boundary u v x w p d)
    {L : ℕ} (pos : 0 < L) (cue : d ∣ L) (rep : u^[L] (v^[w] x) = v^[w] x) :
    p ≤ L := by
  by_contra! small
  let j := min (w-1) (L-1)
  let i := p+j-L
  have hj : j < w := by unfold j; omega
  have hi : w ≤ i := by unfold i j; omega
  have il : i < p := by unfold i j; omega
  have eq : i+L = p+j := by unfold i; omega
  have same := congrArg (fun n : ℕ => n%d) eq
  simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd cue,Nat.mod_eq_zero_of_dvd hd,
    Nat.zero_add,Nat.add_zero,Nat.mod_mod] at same
  have tail (t : ℕ) (ht : w ≤ t) : advance u v w 0 t x = u^[t-w] (v^[w] x) := by
    simp only [advance,Nat.zero_min,Nat.sub_zero,Nat.zero_add,min_eq_left ht,iterate_zero_apply]
  apply ok i il j (by omega) same
  rw [tail i hi,tail p fit.le,advance,Nat.sub_eq_zero_of_le (by omega : j ≤ w-1+w),
    Nat.sub_eq_zero_of_le (by omega : j ≤ w-1),Nat.min_zero,min_eq_right (by omega : j ≤ w-1),
    iterate_zero_apply,iterate_zero_apply,← iterate_add_apply,
    show j+(p-w)=i-w+L by omega,iterate_add_apply,rep]

theorem joint_period [Fintype S] (u v : Equiv.Perm S) (x : S) (hw : 0 < w) (fit : w < p)
    (hd : d ∣ p) (ok : Boundary u v x w p d) :
    p ≤ Nat.lcm d (minimalPeriod u (v^[w] x)) := by
  have h := period_pos u (v^[w] x)
  exact span u v x hw fit hd ok (Nat.lcm_pos (Nat.pos_of_dvd_of_pos hd (by omega)) h)
    (Nat.dvd_lcm_left _ _) (isPeriodicPt_iff_minimalPeriod_dvd.mpr (Nat.dvd_lcm_right _ _))

theorem product_floor [Fintype S] (u v : Equiv.Perm S) (x : S) (hw : 0 < w) (fit : w < p)
    (hd : d ∣ p) (ok : Boundary u v x w p d) : p ≤ d * Fintype.card S := by
  have h := period_pos u (v^[w] x)
  have dp := Nat.pos_of_dvd_of_pos hd (show 0 < p by omega)
  exact (joint_period u v x hw fit hd ok).trans
    ((Nat.le_of_dvd (Nat.mul_pos dp h) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).trans
      (Nat.mul_le_mul_left d minimalPeriod_le_card))

theorem rigid [Fintype S] (u v : Equiv.Perm S) (x : S) (hw : 0 < w) (fit : w < m*m)
    (hd : d ∣ m*m) (lock : ∀ r, 0 < r → r ≤ Fintype.card S → r ∣ m)
    (ok : Boundary u v x w (m*m) d) : d = m*m := by
  have mp : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at fit)
  have dp := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos mp mp)
  have hr := lock _ (period_pos u (v^[w] x)) minimalPeriod_le_card
  have lower := joint_period u v x hw fit hd ok
  have upper := Nat.lcm_dvd hd (dvd_trans hr (dvd_mul_right m m))
  have eq := le_antisymm (Nat.le_of_dvd (Nat.mul_pos mp mp) upper) lower
  have dm : m*m ∣ d*m := eq ▸ Nat.lcm_dvd (dvd_mul_right d m) (dvd_trans hr (dvd_mul_left m d))
  have md := Nat.dvd_of_mul_dvd_mul_right mp dm
  rw [Nat.lcm_eq_left (dvd_trans hr md)] at lower
  exact le_antisymm (Nat.le_of_dvd (Nat.mul_pos mp mp) hd) lower

open DeepThought.OverlapClock DeepThought.RootClock
open scoped Fin.CommRing

def label (w q t : ℕ) := if t < w+w then t%(q+1) else q+1+(t-w)%q

theorem labels (w t : ℕ) (hq : 0 < q) : label w q t < 2*q+1 := by
  have := Nat.mod_lt t (show 0 < q+1 by omega)
  have := Nat.mod_lt (t-w) hq
  unfold label
  split <;> omega

theorem reduce_step (u : Equiv.Perm S) (x : S) (r t : ℕ) (e : u^[r] x = x) :
    u^[t] x = u^[t%r] x := by
  have per : IsPeriodicPt u r x := e
  have y : u^[r*(t/r)] x = x :=
    isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_trans per.minimalPeriod_dvd (dvd_mul_right _ _))
  calc
    _ = u^[t%r+r*(t/r)] x := by rw [Nat.mod_add_div]
    _ = _ := by rw [iterate_add_apply,y]

theorem compressed (hk : 0 < k) (hq : q = 2*k+1) (hw : w = k*(q+1))
    (hp : q ∣ p) (fit : w+w-1 ≤ p) (a b i j : ℕ) (ha : a < w) (hb : b < w)
    (same : label w q i = label w q j) :
    advance (short q) (tick (q+1)) w a i 0 ≠
    advance (short q) (tick (q+1)) w b j
      (advance (short q) (tick (q+1)) w a p 0) := by
  let u := short q
  let v := tick (q+1)
  let y := advance u v w a p 0
  have midEq (s : Fin (q+1)) (c : ℕ) (hc : c < w) :
      mid u v w s c = advance u v w c w s := by
    rw [advance,Nat.sub_eq_zero_of_le (by omega : w ≤ c+w),iterate_zero_apply,
      min_eq_right (by omega : w-c ≤ w),min_eq_left hc.le]; rfl
  have sep (c f : ℕ) (hc : c < w) (hf : f < w) : mid u v w 0 c ≠ mid u v w y f := by
    rw [midEq _ _ hc,midEq _ _ hf]
    have aux : y = advance u v w c p 0 := by
      unfold y v
      rw [finish (full hw) _ _ _ (by omega),finish (full hw) _ _ _ (by omega)]
    rw [aux]
    exact readout hk hq hw hp fit c f w hc hf
  have mi := Nat.mod_lt i (show 0 < q+1 by omega)
  have mj := Nat.mod_lt j (show 0 < q+1 by omega)
  unfold label at same
  change advance u v w a i 0 ≠ advance u v w b j y
  split_ifs at same with hi hj hj
  · obtain ⟨c,hc,e⟩ := slide (u:=u) (full hw) 0 a i ha hi
    obtain ⟨f,hf,g⟩ := slide (u:=u) (full hw) y b j hb hj
    intro he
    unfold v at he
    rw [he,g,reduce_step _ _ _ j (full_tick (q:=q) _),reduce_step _ _ _ i (full_tick (q:=q) _),same] at e
    exact sep c f hc hf (((tick (q+1)).injective.iterate _) e.symm)
  · omega
  · omega
  · have eq : advance u v w a i 0 = advance u v w a j 0 := by
      unfold v
      rw [finish (full hw) _ _ _ (by omega),finish (full hw) _ _ _ (by omega),
        reduce_step _ _ _ (i-w) (loop (by omega : 3 ≤ q)),
        reduce_step _ _ _ (j-w) (loop (by omega : 3 ≤ q)),Nat.add_left_cancel same]
    rw [eq]
    exact readout hk hq hw hp fit a b j ha hb
end DeepThought.LapCue
