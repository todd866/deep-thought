import TwistRecord
import Mathlib.Data.Int.ModEq

/-! One adaptive binary reading per bit of winding. Each probe resets the
phase to cancel the residue already recovered, then evolves for one unit
of time. Spatial precision doubles with each probe. -/
namespace DeepThought.WindingBinary
open Real TwistRecord

/-- The policy has access only to binary replies. A true reply means that
the next digit is zero. The arguments to the sensor are the step and the
current residue, both available before the reading. -/
def decode (read : ℕ → ℤ → Bool) : ℕ → ℤ
  | 0 => 0
  | i + 1 =>
    let r := decode read i
    if read i r then r else r + 2 ^ i

theorem bounds (read : ℕ → ℤ → Bool) (i : ℕ) :
    0 ≤ decode read i ∧ decode read i < 2 ^ i := by
  induction i with
  | zero => simp [decode]
  | succ i ih =>
    simp only [decode, pow_succ]
    split <;> omega

noncomputable section

def phase (n : ℤ) (i : ℕ) (r : ℤ) : Circle :=
  flow n (1 / 2 ^ (i + 1)) 1 (Circle.exp (-(2 * π * r / 2 ^ (i + 1))))

def sensor (n : ℤ) (i : ℕ) (r : ℤ) : Bool := bit (phase n i r)

/-- A correct prefix leaves only the parity of the remaining quotient
visible. Either branch lifts the known congruence by one binary digit. -/
theorem step {n r : ℤ} {i : ℕ} (h : (2 : ℤ) ^ i ∣ n - r) :
    (phase n i r = 1 ∧ (2 : ℤ) ^ (i + 1) ∣ n - r) ∨
    (phase n i r = Circle.exp π ∧ (2 : ℤ) ^ (i + 1) ∣ n - (r + 2 ^ i)) := by
  obtain ⟨k, hk⟩ := h
  have e : phase n i r = Circle.exp (π * k) := by
    have hk' : (n : ℝ) - r = 2 ^ i * (k : ℝ) := by exact_mod_cast hk
    have hn : (n : ℝ) = r + 2 ^ i * (k : ℝ) := by linarith
    rw [phase, flow_formula, mul_one, ← Circle.exp_add, hn, pow_succ]
    congr 1
    field_simp
    ring
  obtain ⟨j, hpar⟩ : ∃ j : ℤ, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
  rcases hpar with h | h <;> subst k
  · left
    refine ⟨?_, j, ?_⟩
    · rw [e, Circle.exp_eq_one]
      exact ⟨j, by push_cast; ring⟩
    · rw [hk, pow_succ]
      ring
  · right
    refine ⟨?_, j, ?_⟩
    · rw [e, Circle.exp_eq_exp]
      exact ⟨j, by push_cast; ring⟩
    · rw [sub_add_eq_sub_sub, hk, pow_succ]
      ring

theorem residue (n : ℤ) (i : ℕ) : (2 : ℤ) ^ i ∣ n - decode (sensor n) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases step ih with ⟨e, h⟩ | ⟨e, h⟩
    · have b : sensor n i (decode (sensor n) i) = true := (congrArg bit e).trans opposite.1
      simpa [decode, b] using h
    · have b : sensor n i (decode (sensor n) i) = false := (congrArg bit e).trans opposite.2
      simpa [decode, b] using h

/-- Each ideal read on the actual path is at the centre of a semicircle. -/
theorem full_margin (n : ℤ) (i : ℕ) :
    |(phase n i (decode (sensor n) i) : ℂ).re| = 1 := by
  rcases step (residue n i) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    simp [e, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem decoded (n : ℤ) (i : ℕ) : decode (sensor n) i = n % 2 ^ i := by
  obtain ⟨lo, hi⟩ := bounds (sensor n) i
  exact (Int.emod_eq_of_lt lo hi).symm.trans (Int.modEq_iff_dvd.mpr (residue n i))

/-- The same decoder succeeds with additive errors strictly below one in
the measured real component. Only errors on the ideal path are constrained.
This says nothing about errors in setting the probe coordinates or the clock. -/
theorem robust (n : ℤ) (readout : ℕ → ℤ → ℝ) (k : ℕ)
    (err : ∀ i, i < k → |readout i (decode (sensor n) i) -
      (phase n i (decode (sensor n) i) : ℂ).re| < 1) :
    decode (fun i r => decide (0 ≤ readout i r)) k = n % 2 ^ k := by
  rw [← decoded]
  induction k with
  | zero => rfl
  | succ i ih =>
    have prev := ih fun j hj => err j (by omega)
    have close := abs_lt.mp (err i (by omega))
    have b : decide (0 ≤ readout i (decode (sensor n) i)) = sensor n i (decode (sensor n) i) := by
      rcases step (residue n i) with ⟨e, _⟩ | ⟨e, _⟩
      · simp [e] at close
        have h : 0 ≤ readout i (decode (sensor n) i) := by linarith
        exact (decide_eq_true h).trans ((congrArg bit e).trans opposite.1).symm
      · simp [e, Circle.coe_exp, Complex.exp_pi_mul_I] at close
        have h : ¬ 0 ≤ readout i (decode (sensor n) i) := by linarith
        exact (decide_eq_false h).trans ((congrArg bit e).trans opposite.2).symm
    simp only [decode, prev, b]

/-- An interval of 2^i consecutive integers, including a signed interval,
is enough prior information for exact recovery from i readings. -/
theorem recover {n lo : ℤ} {i : ℕ} (hl : lo ≤ n) (hh : n < lo + 2 ^ i) :
    lo + (decode (sensor n) i - lo) % 2 ^ i = n := by
  have e : decode (sensor n) i ≡ n [ZMOD 2 ^ i] := Int.modEq_iff_dvd.mpr (residue n i)
  have hs : (decode (sensor n) i - lo) % 2 ^ i = (n - lo) % 2 ^ i := e.sub_right lo
  rw [hs, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

end
end DeepThought.WindingBinary
