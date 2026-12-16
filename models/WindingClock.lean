import TwistRecord

/-! A clock runs at one fixed rate throughout the experiment. Two candidate
explanations may infer different rates within the same calibration tolerance.
The observer has the complete phase history at transverse position 1. -/

namespace DeepThought.WindingClock
open Real TwistRecord
noncomputable section

def trace (n : ℤ) (r t : ℝ) : Circle := flow n 1 (r * t) 1

theorem trace_formula (n : ℤ) (r t : ℝ) :
    trace n r t = Circle.exp (2 * π * ((n : ℝ) * r) * t) := by
  simp only [trace, flow_formula, mul_one, mul_assoc]

/-- Distinct effective rates differ by half a turn at a suitable time. -/
theorem trace_iff (n m : ℤ) (r s : ℝ) :
    (∀ t : ℝ, trace n r t = trace m s t) ↔ (n : ℝ) * r = (m : ℝ) * s := by
  constructor
  · intro same
    by_contra ne
    let d := (n : ℝ) * r - (m : ℝ) * s
    have hd : d ≠ 0 := sub_ne_zero.mpr ne
    let t := 1 / (2 * d)
    have half : 2 * π * ((n : ℝ) * r) * t = 2 * π * ((m : ℝ) * s) * t + π := by
      apply sub_eq_iff_eq_add'.mp
      rw [show 2 * π * ((n : ℝ) * r) * t - 2 * π * ((m : ℝ) * s) * t =
          2 * π * d * t by unfold d; ring]
      unfold t
      field_simp
    have eq := same t
    rw [trace_formula, trace_formula, half, Circle.exp_eq_exp] at eq
    obtain ⟨k, hk⟩ := eq
    have h : 2 * (k : ℝ) = 1 := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    have : 2 * k = (1 : ℤ) := by exact_mod_cast h
    omega
  · intro eq t
    rw [trace_formula, trace_formula, eq]

/-- Constraining both hypotheses to the very same nonzero rate removes
the ambiguity, even if its value is unknown. -/
theorem same_rate_iff (n m : ℤ) {r : ℝ} (hr : r ≠ 0) :
    (∀ t : ℝ, trace n r t = trace m r t) ↔ n = m := by
  rw [trace_iff, mul_left_inj' hr, Int.cast_inj]

def Overlap (n m : ℤ) (ε : ℝ) : Prop :=
  ∃ r s : ℝ, |r - 1| ≤ ε ∧ |s - 1| ≤ ε ∧ ∀ t : ℝ, trace n r t = trace m s t

/-- The least relative error is the difference divided by the sum.
Opposite calibration errors of exactly that size attain the boundary. -/
theorem overlap_iff {n m : ℤ} (hn : 0 < n) (hnm : n ≤ m) (ε : ℝ) :
    Overlap n m ε ↔ (m : ℝ) - n ≤ ε * ((m : ℝ) + n) := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have hm := h.trans_le hle
  constructor
  · rintro ⟨r, s, hr, hs, eq⟩
    have upper := mul_le_mul_of_nonneg_left (abs_le.mp hr).2 h.le
    have lower := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 hm.le
    linarith [(trace_iff n m r s).mp eq]
  · intro small
    let d := ((m : ℝ) - n) / ((m : ℝ) + n)
    have pos := add_pos hm h
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hle) pos.le
    have bound : d ≤ ε := (div_le_iff₀ pos).mpr small
    refine ⟨1 + d, 1 - d, ?_, ?_, (trace_iff _ _ _ _).mpr ?_⟩
    · rwa [add_sub_cancel_left, abs_of_nonneg hd]
    · rwa [show 1 - d - 1 = -d by ring, abs_neg, abs_of_nonneg hd]
    · unfold d
      field_simp
      ring

/-- Below unit relative error, a fixed positive winding can only be
confused with larger windings up to this finite cutoff. -/
theorem range_iff {n m : ℤ} (hn : 0 < n) (hnm : n ≤ m) {ε : ℝ} (he : ε < 1) :
    Overlap n m ε ↔ (m : ℝ) ≤ (n : ℝ) * (1 + ε) / (1 - ε) := by
  rw [overlap_iff hn hnm, le_div_iff₀ (sub_pos.mpr he)]
  constructor <;> intro h <;> linarith

/-- For every positive tolerance, some arbitrarily large adjacent
windings have identical complete histories under admissible clocks. -/
theorem adjacent {ε : ℝ} (he : 0 < ε) (B : ℤ) :
    ∃ n : ℤ, B < n ∧ 0 < n ∧ Overlap n (n + 1) ε := by
  obtain ⟨k, hk⟩ := exists_int_gt (1 / ε)
  let n := max B k + 1
  have hkn : (k : ℝ) < n := by exact_mod_cast (show k < n by unfold n; omega)
  have hp := (one_div_pos.mpr he).trans (hk.trans hkn)
  have hn : 0 < n := by exact_mod_cast hp
  refine ⟨n, by unfold n; omega, hn, (overlap_iff hn (by omega) ε).mpr ?_⟩
  push_cast
  linarith [(div_lt_iff₀ he).mp (hk.trans hkn)]

end
end DeepThought.WindingClock
