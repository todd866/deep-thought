import BlindWriter
namespace DeepThought.JitterWidth
open Function DeepThought.BlindWriter
variable {S : Type} {p w h m : ℕ}

-- State after t ticks of a lap. The burst begins at offset a and lasts w ticks.
def advance (u v : Equiv.Perm S) (w a t : ℕ) (s : S) :=
  u^[t-(a+w)] (v^[min w (t-a)] (u^[min a t] s))

theorem silence [Fintype S] (u : Equiv.Perm S) (s : S)
    (lock : ∀ r, 0 < r → r ≤ Fintype.card S → r ∣ p) : u^[p] s = s := by
  change IsPeriodicPt u p s
  rw [isPeriodicPt_iff_minimalPeriod_dvd]
  exact lock _ (period_pos u s) minimalPeriod_le_card

-- Early on lap zero and delayed by w on lap one. Compare the two phase-w readings.
theorem collision [Fintype S] (u v : Equiv.Perm S) (s : S)
    (lock : ∀ r, 0 < r → r ≤ Fintype.card S → r ∣ p) (hw : w ≤ p) :
    advance u v w w w (advance u v w 0 p s) = advance u v w 0 w s := by
  simp only [advance, min_self, Nat.zero_min, Nat.sub_zero, Nat.zero_add,
    Nat.sub_self, Nat.min_zero, Nat.sub_eq_zero_of_le (show w ≤ w+w by omega),
    min_eq_left hw, iterate_zero_apply]
  rw [← iterate_add_apply, Nat.add_sub_of_le hw, silence u _ lock]

theorem obstruction [Fintype S] (u v : Equiv.Perm S) (s : S)
    (lock : ∀ r, 0 < r → r ≤ Fintype.card S → r ∣ p)
    (fit : h+w ≤ p) (narrow : w ≤ h) :
    ∃ a ≤ h, advance u v w a w (advance u v w 0 p s) = advance u v w 0 w s :=
  ⟨w,narrow,collision u v s lock (by omega)⟩

-- One increment for each active tick. t is the phase and j counts completed laps.
def count (w j a t : ℕ) := w*j + min w (t-a)

theorem range_bound {a : ℕ} (ha : a ≤ h) (w t : ℕ) :
    min w (t-h) ≤ min w (t-a) ∧ min w (t-a) ≤ min w (t-h)+h := by omega

theorem robust (wide : h < w) {i j a b : ℕ} (hi : i < m) (hj : j < m)
    (ha : a ≤ h) (hb : b ≤ h) (t : ℕ)
    (eq : count w i a t % (w*m) = count w j b t % (w*m)) : i = j := by
  obtain ⟨a1,a2⟩ := range_bound ha w t
  obtain ⟨b1,b2⟩ := range_bound hb w t
  have ui := Nat.mul_le_mul_left w hi
  have uj := Nat.mul_le_mul_left w hj
  rw [Nat.mul_succ] at ui uj
  let base := min w (t-h)
  have e : Nat.ModEq (w*m) (count w i a t - base) (count w j b t - base) := by
    apply Nat.ModEq.add_left_cancel' base
    rw [Nat.add_sub_of_le (by unfold count base; omega : base ≤ count w i a t),
      Nat.add_sub_of_le (by unfold count base; omega : base ≤ count w j b t)]
    exact eq
  unfold Nat.ModEq at e
  unfold count base at e
  rw [Nat.mod_eq_of_lt (by omega : w*i + min w (t-a) - min w (t-h) < w*m),
      Nat.mod_eq_of_lt (by omega : w*j + min w (t-b) - min w (t-h) < w*m)] at e
  rcases lt_trichotomy i j with l|l|l
  · have f := Nat.mul_le_mul_left w l
    rw [Nat.mul_succ] at f
    omega
  · exact l
  · have f := Nat.mul_le_mul_left w l
    rw [Nat.mul_succ] at f
    omega

open scoped Fin.CommRing
variable {r : ℕ} [NeZero r]

def tick (r : ℕ) [NeZero r] : Equiv.Perm (Fin r) := Equiv.addRight 1

theorem ticks (s : Fin r) (t : ℕ) : (tick r)^[t] s = s + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply',ih]
    change s + (t : Fin r) + 1 = _
    simp [add_assoc]

theorem readout (j w a t : ℕ) :
    advance (Equiv.refl _) (tick r) w a t (↑(w*j : ℕ) : Fin r) = ↑(count w j a t) := by
  simp [advance, ticks, count]

theorem complete_lap (fit : h+w ≤ p) {a : ℕ} (ha : a ≤ h) (j : ℕ) :
    advance (Equiv.refl _) (tick r) w a p (↑(w*j : ℕ) : Fin r) = ↑(w*(j+1) : ℕ) := by
  rw [readout, count, min_eq_left (by omega : w ≤ p-a), Nat.mul_succ]

-- The offset may change separately on each lap.
def start (r p w : ℕ) [NeZero r] (offset : ℕ → ℕ) : ℕ → Fin r
  | 0 => 0
  | j+1 => advance (Equiv.refl _) (tick r) w (offset j) p (start r p w offset j)

def report (r p w : ℕ) [NeZero r] (offset : ℕ → ℕ) (j t : ℕ) : Fin r :=
  advance (Equiv.refl _) (tick r) w (offset j) t (start r p w offset j)

theorem laps (fit : h+w ≤ p) {offset : ℕ → ℕ} (valid : ∀ i, offset i ≤ h) (j : ℕ) :
    start r p w offset j = ↑(w*j : ℕ) := by
  induction j with
  | zero => simp [start]
  | succ j ih => rw [start,ih,complete_lap fit (valid j)]

theorem decode [NeZero (w*m)] (fit : h+w ≤ p) (wide : h < w)
    {a b : ℕ → ℕ} (ha : ∀ i, a i ≤ h) (hb : ∀ j, b j ≤ h)
    {i j : ℕ} (hi : i < m) (hj : j < m) (t : ℕ)
    (eq : report (w*m) p w a i t = report (w*m) p w b j t) : i = j := by
  rw [report, report, laps fit ha, laps fit hb, readout, readout,
      ← Fin.val_inj, Fin.val_natCast, Fin.val_natCast] at eq
  exact robust wide hi hj (ha i) (hb j) t eq

theorem sharp_example {B : ℕ} [Fintype S] (u v : Equiv.Perm S) (s : S)
    (budget : Fintype.card S ≤ B) (fit : h+w ≤ B.factorial) (narrow : w ≤ h) :
    ∃ a ≤ h, advance u v w a w (advance u v w 0 B.factorial s) = advance u v w 0 w s :=
  obstruction u v s (fun _ hr le => Nat.dvd_factorial hr (le.trans budget)) fit narrow

-- A smaller two-lap detector: silence increments and pulse reflects modulo three.
def flip : Equiv.Perm (Fin 3) := Equiv.neg _

theorem double_flip (s : Fin 3) : flip^[2] s = s := by
  change -(-s) = s
  simp

theorem past_burst (s : Fin 3) {t a : ℕ} (endp : a+2 ≤ t) :
    advance (tick 3) flip 2 a t s = s + ↑(t-2 : ℕ) := by
  rw [advance, min_eq_left (by omega : 2 ≤ t-a), double_flip,
      min_eq_left (by omega : a ≤ t), ticks, ticks, add_assoc, ← Nat.cast_add,
      show a + (t-(a+2)) = t-2 by omega]

theorem small_advance (a : ℕ) (ha : a ≤ 1) :
    advance (tick 3) flip 2 a 60 0 = 1 := by
  rw [past_burst _ (by omega)]
  decide +kernel

theorem small_separation (a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) (t : ℕ) :
    advance (tick 3) flip 2 a t 0 ≠ advance (tick 3) flip 2 b t 1 := by
  by_cases e : 3 ≤ t
  · rw [past_burst _ (by omega), past_burst _ (by omega)]
    simp
  · interval_cases t <;> interval_cases a <;> interval_cases b <;> decide +kernel

theorem two_fail [Fintype S] (small : Fintype.card S ≤ 2) (u v : Equiv.Perm S) (s : S) :
    advance u v 2 0 60 s = s := by
  have fix (g : Equiv.Perm S) (t : ℕ) (even : 2 ∣ t) (x : S) : g^[t] x = x := by
    apply silence
    intro a ha he
    have lim := he.trans small
    interval_cases a
    · exact one_dvd _
    · exact even
  change u^[58] (v^[2] s) = s
  rw [fix v 2 (by decide), fix u 58 (by decide)]

end DeepThought.JitterWidth
