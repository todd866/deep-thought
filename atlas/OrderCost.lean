import BurstPacking
namespace DeepThought.OrderCost
open Function DeepThought.JitterWidth DeepThought.BlindWriter

variable {S : Type} {u v : Equiv.Perm S} {p h w m : ℕ}

-- Undo one silent tick after a high tick.
def relative (u v : Equiv.Perm S) := v.trans u.symm

theorem shift (comm : ∀ y, v (u y) = u (v y)) (s : S) (a b : ℕ) :
    v^[b] (u^[a] s) = u^[a+b] ((relative u v)^[b] s) := by
  have move (k : ℕ) (x : S) : v (u^[k] x) = u^[k] (v x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', comm, ih, iterate_succ_apply']
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [iterate_succ_apply', ih, move, ← Nat.add_assoc, iterate_succ_apply u,
      iterate_succ_apply' (relative u v)]
    simp [relative]

theorem view (comm : ∀ y, v (u y) = u (v y)) (wide : h < w)
    (s : S) (b : ℕ) (hb : b ≤ h) :
    advance u v w (h-b) h s = u^[h] ((relative u v)^[b] s) := by
  rw [advance,Nat.sub_eq_zero_of_le (by omega : h ≤ h-b+w),iterate_zero_apply,
    min_eq_left (by omega : h-b ≤ h),show h-(h-b)=b by omega,
    min_eq_right (by omega : b ≤ w),shift comm, Nat.sub_add_cancel hb]

-- Only all-early prior laps and readings at phase h are used.
def Resolves (u v : Equiv.Perm S) (s : S) (p w h m : ℕ) :=
  ∀ i j, i < m → j < m → ∀ a b, a ≤ h → b ≤ h →
    advance u v w a h ((advance u v w 0 p)^[i] s) =
      advance u v w b h ((advance u v w 0 p)^[j] s) → i = j

variable [Fintype S]

omit [Fintype S] in
theorem lap (comm : ∀ y, v (u y) = u (v y)) (fit : w ≤ p)
    (off : ∀ y, u^[p] y = y) (s : S) :
    advance u v w 0 p s = (relative u v)^[w] s := by
  rw [advance,Nat.zero_add,Nat.sub_zero,min_eq_left fit,Nat.zero_min,
    shift comm,Nat.zero_add,← iterate_add_apply,Nat.sub_add_cancel fit,off]

theorem need_offsets (comm : ∀ y, v (u y) = u (v y)) (fit : h+w ≤ p)
    (wide : h < w) (off : ∀ y, u^[p] y = y)
    (s : S) (many : 2 ≤ m) (ok : Resolves u v s p w h m) :
    h < minimalPeriod (relative u v) s := by
  let r := minimalPeriod (relative u v) s
  have pos : 0 < r := period_pos _ _
  by_contra! small
  have b : w%r ≤ h := (Nat.mod_lt _ pos).le.trans small
  have e := ok 0 1 (by omega) (by omega) (h-w%r) (h-0) (by omega) (by omega)
  rw [iterate_zero_apply, iterate_one, lap comm (by omega) off,
      view comm wide _ _ b,view comm wide _ 0 (by omega),iterate_zero_apply] at e
  have z : IsPeriodicPt (relative u v) r s := isPeriodicPt_minimalPeriod _ _
  exact Nat.zero_ne_one (e (congrArg _ (z.iterate_mod_apply w)))

theorem order_cost (comm : ∀ y, v (u y) = u (v y)) (fit : h+w ≤ p)
    (wide : h < w) (off : ∀ y, u^[p] y = y)
    (s : S) (many : 2 ≤ m) (ok : Resolves u v s p w h m) :
    m*(h+1) ≤ Fintype.card S := by
  let g := relative u v
  let f := advance u v w 0 p
  let read := fun z : Fin m × Fin (h+1) => g^[z.2.val] (f^[z.1.val] s)
  have distinct (a b : Fin (h+1)) (e : g^[a.val] s = g^[b.val] s) : a = b := by
    have away (i j : Fin (h+1)) (lt : i.val < j.val) (eq : g^[i.val] s = g^[j.val] s) : False := by
      have z : IsPeriodicPt g (j.val-i.val) s := by
        apply g.injective.iterate i.val
        rw [← iterate_add_apply, Nat.add_sub_of_le lt.le,eq]
      have lo := Nat.le_of_dvd (by omega : 0 < j.val-i.val) z.minimalPeriod_dvd
      have hi : h < minimalPeriod g s := need_offsets comm fit wide off s many ok
      omega
    rcases lt_trichotomy a.val b.val with l|l|l
    · exact (away a b l e).elim
    · exact Fin.ext l
    · exact (away b a l e.symm).elim
  have inj : Injective read := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    change g^[a.val] (f^[i.val] s) = g^[b.val] (f^[j.val] s) at e
    have ij : i = j := by
      apply Fin.ext
      apply ok i.val j.val i.isLt j.isLt (h-a.val) (h-b.val) (by omega) (by omega)
      rw [view comm wide _ _ (by omega),view comm wide _ _ (by omega)]
      exact congrArg _ e
    subst j
    have fe : f = g^[w] := funext (lap comm (by omega) off)
    rw [fe, ← iterate_mul, ← iterate_add_apply, ← iterate_add_apply,
      Nat.add_comm a.val, Nat.add_comm b.val, iterate_add_apply, iterate_add_apply] at e
    have ab := distinct a b ((g.injective.iterate _) e)
    rw [ab]
  simpa using Fintype.card_le_of_injective _ inj

open DeepThought.BurstPacking

theorem commuting_420 (comm : ∀ y, v (u y) = u (v y)) (s : S)
    (ok : Resolves u v s 420 2 1 4) : 8 ≤ Fintype.card S := by
  by_contra! small
  have off (y : S) : u^[420] y = y := by
    apply silence
    intro r hr le
    have h : r ≤ 7 := by omega
    interval_cases r <;> decide
  have b := order_cost comm (by decide : 1+2 ≤ 420) (by decide) off s (by decide) ok
  omega

theorem any_420 (s : S) (ok : Resolves u v s 420 2 1 4) : 6 ≤ Fintype.card S := by
  by_contra! small
  have lock : ∀ r, 0 < r → r ≤ Fintype.card S → r ∣ 420 := by
    intro r hr le
    have h : r ≤ 5 := by omega
    interval_cases r <;> decide
  have sep : separate u v (fun i : Fin 4 => (advance u v 2 0 420)^[i.val] s) := by
    intro i j x hi hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    apply Fin.ext
    rcases hi with e|e <;> rcases hj with f|f
    · exact ok _ _ i.isLt j.isLt 1 1 le_rfl le_rfl (e.symm.trans f)
    · exact ok _ _ i.isLt j.isLt 1 0 le_rfl (by decide) (e.symm.trans f)
    · exact ok _ _ i.isLt j.isLt 0 1 (by decide) le_rfl (e.symm.trans f)
    · exact ok _ _ i.isLt j.isLt 0 0 (by decide) (by decide) (e.symm.trans f)
  have b := lower u v s (by decide : 2 ≤ 4) (by decide : 2 ≤ 420) lock sep
  omega

theorem order_matters : high (quiet 0) ≠ quiet (high 0) := by decide +kernel

theorem whole_burst (x : Fin 6) : high (high (quiet x)) = quiet (high (high x)) := by
  fin_cases x <;> rfl

theorem same_lap (a : Fin 2) (x : Fin 6) :
    advance quiet high 2 a.val 420 x = advance quiet high 2 a.val 60 x := by
  rw [later _ _ _ (by omega) (by decide),later _ _ _ (by omega) (by decide)]
  have cyc : IsPeriodicPt quiet 5 x := by
    change quiet^[5] x = x
    fin_cases x <;> rfl
  rw [← cyc.iterate_mod_apply (420-2), ← cyc.iterate_mod_apply (60-2)]

-- The same six-state trajectory therefore handles arbitrary schedules at period 420.
def starts (a : ℕ → Fin 2) : ℕ → Fin 6
  | 0 => 1
  | i+1 => advance quiet high 2 (a i).val 420 (starts a i)

theorem same_starts (a : ℕ → Fin 2) (i : ℕ) : starts a i = record a i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [starts,same_lap,ih,record]

theorem six (a b : ℕ → Fin 2) (i j : ℕ) (hi : i < 4) (hj : j < 4) (t : ℕ)
    (e : advance quiet high 2 (a i).val t (starts a i) =
         advance quiet high 2 (b j).val t (starts b j)) : i = j := by
  rw [same_starts, same_starts] at e
  exact robust_four _ _ _ _ hi hj _ e

theorem eight (a b : ℕ → ℕ) (ha : ∀ i, a i ≤ 1) (hb : ∀ i, b i ≤ 1)
    (i j : ℕ) (hi : i < 4) (hj : j < 4) (t : ℕ)
    (e : report 8 420 2 a i t = report 8 420 2 b j t) : i = j :=
  decode (by decide : 1+2 ≤ 420) (by decide) ha hb hi hj t e

end DeepThought.OrderCost
