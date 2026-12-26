import DriftingRecord
import TritRelay
namespace DeepThought.MidpointClock
open Real DeepThought.DriftingRecord
noncomputable section

-- Absolute determinant for two registrations separated by t ticks.
def gain (d t : ℕ) := |sin (t * π / (d:ℝ))|

theorem periodic (d t j : ℕ) (hd : 0 < d) :
    gain d (t + d*j) = gain d t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    conv_lhs =>
      unfold gain
      rw [Nat.cast_add, show ((↑(t+d*j) + (d:ℝ)) * π / d) =
        (↑(t+d*j) * π / (d:ℝ)) + π by field_simp, sin_add_pi, abs_neg]
    exact ih

theorem residue (d t : ℕ) (hd : 0 < d) :
    gain d t = gain d (t % d) := by
  simpa only [Nat.mod_add_div] using periodic d (t%d) (t/d) hd

theorem common_mark {m d : ℕ} (hm : Odd m) (hd : 0 < d) (h : d ∣ m) :
    gain d (m/2) = gain d (d/2) := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨a,ha⟩ := (Nat.odd_mul.mp hm).1
  obtain ⟨b,hb⟩ := (Nat.odd_mul.mp hm).2
  have e : d * u / 2 = d/2 + d*b := by
    rw [hb, mul_add, mul_one, ← mul_assoc, mul_comm d 2, mul_assoc]
    omega
  rw [e, periodic d _ _ hd]

theorem fold (d t : ℕ) (ht : t ≤ d) (hd : 0 < d) :
    gain d (d-t) = gain d t := by
  unfold gain
  rw [Nat.cast_sub ht, show ((d:ℝ) - t) * π / d = π - t * π / d by
    field_simp, sin_pi_sub]

theorem rising {d t u : ℕ} (hd : 0 < d) (htu : t ≤ u) (hu : 2*u ≤ d) :
    gain d t ≤ gain d u := by
  have h : (u:ℝ) * π / d ≤ π/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have e : 2*(u:ℝ) ≤ d := by exact_mod_cast hu
    nlinarith [mul_le_mul_of_nonneg_left e pi_pos.le]
  have g : (t:ℝ)*π / d ≤ u*π / d := by gcongr
  have f : 0 ≤ (t:ℝ)*π / d := by positivity
  unfold gain
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi f (by linarith [pi_pos])),
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (f.trans g) (by linarith [pi_pos]))]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h g

theorem optimal {m d : ℕ} (hm : Odd m) (hd : 0 < d) (h : d ∣ m) (t : ℕ) :
    gain d t ≤ gain d (m/2) := by
  rw [common_mark hm hd h, residue d t hd]
  have e := Nat.mod_lt t hd
  by_cases a : t%d ≤ d/2
  · exact rising hd a (by omega)
  · rw [← fold d (t%d) e.le hd]
    exact rising hd (by omega) (by omega)

theorem floor_bound {m d : ℕ} (hm : Odd m) (hd : 1 < d) (h : d ∣ m) :
    Real.sqrt 3 / 2 ≤ gain d (m/2) := by
  rw [common_mark hm (by omega) h]
  have e : 2*(d/2) ≤ d := by omega
  have f : d ≤ 3*(d/2) := by omega
  have a : π/3 ≤ (↑(d/2:ℕ):ℝ)*π/d := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have b : (d:ℝ) ≤ 3*↑(d/2:ℕ) := by exact_mod_cast f
    nlinarith [mul_le_mul_of_nonneg_left b pi_pos.le]
  have c : (↑(d/2:ℕ):ℝ)*π/d ≤ π/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have b : 2*(↑(d/2:ℕ):ℝ) ≤ d := by exact_mod_cast e
    nlinarith [mul_le_mul_of_nonneg_left b pi_pos.le]
  rw [← sin_pi_div_three]
  exact (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) c a).trans (le_abs_self _)

theorem recover {m d : ℕ} (hm : Odd m) (hd : 1 < d) (h : d ∣ m) (a : ℝ) :
    Function.Injective (fun s => (record a s, record (a + ↑(m/2:ℕ)*π/d) s)) := by
  rw [two_views, add_sub_cancel_left]
  have b := floor_bound hm hd h
  unfold gain at b
  exact abs_pos.mp (lt_of_lt_of_le (by positivity) b)

def universal (m t : ℕ) : Prop :=
  ∀ d : ℕ, 1 < d → d ∣ m → ∀ j : ℕ, gain d j ≤ gain d t

theorem even_failure (r t : ℕ) (hr : 1 < r) : ¬ universal (2*r) t := by
  intro h
  have best := h (2*r) (by omega) (dvd_refl _) r
  have one : gain (2*r) r = 1 := by
    unfold gain
    push_cast
    rw [show (r:ℝ)*π/(2*r) = π/2 by field_simp, sin_pi_div_two, abs_one]
  rw [one] at best
  let a := (t:ℝ)*π/(2*r)
  have b : 1 ≤ |sin a| := by unfold gain at best; push_cast at best; exact best
  have c : cos a = 0 := by
    have sq := sq_abs (sin a)
    nlinarith [sin_sq_add_cos_sq a, sq_nonneg (cos a)]
  have zero : gain r t = 0 := by
    unfold gain
    rw [show (t:ℝ)*π/r = 2*a by unfold a; field_simp, sin_two_mul, c]
    simp
  have small := h r hr (dvd_mul_left _ _) 1
  rw [zero] at small
  have pos : 0 < gain r 1 := by
    unfold gain
    rw [Nat.cast_one, one_mul]
    apply abs_pos.mpr
    apply ne_of_gt
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    exact div_lt_self pi_pos (by exact_mod_cast hr)
  exact (not_le.mpr pos) small

theorem classification (m : ℕ) (hm : 2 < m) :
    (∃ t, universal m t) ↔ Odd m := by
  constructor
  · rintro ⟨t,h⟩
    by_contra hn
    obtain ⟨r,hr⟩ := Nat.not_odd_iff_even.mp hn
    rw [show m = 2*r by omega] at h
    exact even_failure r t (by omega) h
  · intro ho
    exact ⟨m/2, fun _ hd h j => optimal ho (by omega) h j⟩

open DeepThought.TritRelay

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem marker : step^[121] start = (1,1,1,1,1) := by decide +kernel

theorem internal_readout (t : ℕ) :
    step^[t] start = (1,1,1,1,1) ↔ t % 243 = 121 := by
  rw [← marker]
  constructor
  · intro e
    by_cases h : t ≤ 121
    · have a := repeated h e
      omega
    · have a := repeated (by omega : 121 ≤ t) e.symm
      omega
  · intro h
    have p : step^[t/243 * 243] start = start := by
      change Function.IsPeriodicPt step (t/243 * 243) start
      rw [Function.isPeriodicPt_iff_minimalPeriod_dvd, period]
      exact dvd_mul_left _ _
    conv_lhs => rw [show t = 121 + t/243 * 243 by omega, Function.iterate_add_apply, p]

theorem triggered {d t : ℕ} (hd : 1 < d) (h : d ∣ 243)
    (hit : step^[t] start = (1,1,1,1,1)) (j : ℕ) :
    gain d j ≤ gain d t := by
  have e := (internal_readout t).mp hit
  obtain ⟨b,hb⟩ := h
  have a : t = 121 + d * (b * (t/243)) := by
    rw [← mul_assoc, ← hb]; omega
  rw [a, periodic d _ _ (by omega)]
  exact optimal (m:=243) (by decide) (by omega) ⟨b,hb⟩ j

end
end DeepThought.MidpointClock
