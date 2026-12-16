import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A countable family of labelled pairs viewed in the frame of a common
carrier. The two offsets in each pair are opposite. A freely chosen bit
determines which label receives the positive excursion during its first lobe.

The aggregate averages phasors. The signed sensor reads just the first
label of a chosen pair, with a fixed positive threshold and exact timing. -/
namespace DeepThought.CoherentPairs
open Real Finset Filter Topology
open scoped ContDiff
noncomputable section

abbrev Bits := ℕ → Bool

def excursion (ε : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ε * sin (π / 4 * t / 2^j)

def label (ε : ℝ) (s : Bits) (j : ℕ) (t : ℝ) : ℝ :=
  if s j then excursion ε j t else -excursion ε j t

/-- The cosine and sine means of the first N pairs. -/
def along (ε : ℝ) (s : Bits) (N : ℕ) (t : ℝ) :=
  (N : ℝ)⁻¹ * ∑ j ∈ range N, (cos (label ε s j t) + cos (-label ε s j t)) / 2

def across (ε : ℝ) (s : Bits) (N : ℕ) (t : ℝ) :=
  (N : ℝ)⁻¹ * ∑ j ∈ range N, (sin (label ε s j t) + sin (-label ε s j t)) / 2

theorem smooth_label (ε : ℝ) (s : Bits) (j : ℕ) : ContDiff ℝ ∞ (label ε s j) := by
  have h : ContDiff ℝ ∞ (excursion ε j) :=
    contDiff_const.mul (((contDiff_const.mul contDiff_id).div_const _).sin)
  unfold label
  cases s j
  · exact h.neg
  · exact h

theorem along_eq (ε : ℝ) (s : Bits) (N : ℕ) (t : ℝ) :
    along ε s N t = (N : ℝ)⁻¹ * ∑ j ∈ range N, cos (excursion ε j t) := by
  unfold along
  congr 1
  apply sum_congr rfl
  intro j _
  cases h : s j <;> simp [label, h]

theorem across_zero (ε : ℝ) (s : Bits) (N : ℕ) (t : ℝ) : across ε s N t = 0 := by
  simp [across]

theorem same_resultant (ε : ℝ) (s u : Bits) (N : ℕ) (t : ℝ) :
    (along ε s N t, across ε s N t) = (along ε u N t, across ε u N t) := by
  rw [along_eq, along_eq, across_zero, across_zero]

theorem coherent {ε : ℝ} (hε : 0 < ε) (hsmall : ε < π / 2) (s : Bits)
    {N : ℕ} (hN : 0 < N) (t : ℝ) :
    0 < cos ε ∧ cos ε ≤ along ε s N t ∧ across ε s N t = 0 := by
  refine ⟨cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hsmall⟩, ?_, across_zero ..⟩
  rw [along_eq, le_inv_mul_iff₀ (Nat.cast_pos.mpr hN)]
  calc
    _ = ∑ _j ∈ range N, cos ε := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      rw [← cos_abs (excursion ε j t)]
      apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos])
      rw [excursion, abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (abs_sin_le_one _)

/-- New slow pairs cluster ever closer to the carrier at each fixed time. -/
theorem fixed_time (ε : ℝ) (s : Bits) (t : ℝ) :
    Tendsto (fun N => along ε s N t) atTop (𝓝 1) := by
  have z := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_div_atTop
    (π / 4 * t)
  have h : Tendsto (fun j => cos (excursion ε j t)) atTop (𝓝 1) := by
    simpa only [excursion, Function.comp_def, sin_zero, mul_zero, cos_zero] using
      (continuous_cos.tendsto _).comp (((continuous_sin.tendsto _).comp z).const_mul ε)
  simpa only [along_eq] using h.cesaro

def threshold (ε : ℝ) := ε * sin (π / 4)

/-- Equality triggers the sensor. The negative and positive reports identify
the orientation at first contact only, as the sine later changes sign. -/
def sensor (ε : ℝ) (s : Bits) (j : ℕ) (t : ℝ) : Option Bool :=
  if threshold ε ≤ label ε s j t then some true
  else if label ε s j t ≤ -threshold ε then some false
  else none

theorem threshold_pos {ε : ℝ} (hε : 0 < ε) : 0 < threshold ε :=
  mul_pos hε (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos]))

theorem sensor_before {ε : ℝ} (hε : 0 < ε) (s : Bits) (j : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (hearly : t < 2^j) : sensor ε s j t = none := by
  have hp : 0 < π / 4 := by linarith [pi_pos]
  have lo : 0 ≤ π / 4 * t / 2^j := by positivity
  have hi : π / 4 * t / 2^j < π / 4 :=
    (div_lt_iff₀ (by positivity)).mpr (mul_lt_mul_of_pos_left hearly hp)
  have small : |label ε s j t| < threshold ε := by
    have e : |label ε s j t| = |excursion ε j t| := by
      cases h : s j <;> simp [label, h]
    rw [e, excursion, abs_mul, abs_of_pos hε,
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi lo (by linarith [pi_pos]))]
    exact mul_lt_mul_of_pos_left (sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [pi_pos]) (by linarith [pi_pos]) hi) hε
  exact (ite_eq_right (not_le.mpr (abs_lt.mp small).2)).trans (ite_eq_right (not_le.mpr (abs_lt.mp small).1))

theorem sensor_first {ε : ℝ} (hε : 0 < ε) (s : Bits) (j : ℕ) :
    sensor ε s j (2^j) = some (s j) := by
  have eq : excursion ε j (2^j) = threshold ε := by
    rw [excursion, mul_div_cancel_right₀ _ (by positivity)]
    rfl
  have hneg : ¬threshold ε ≤ -threshold ε := not_le.mpr (neg_lt_self (threshold_pos hε))
  cases h : s j <;> simp [sensor, label, h, eq, hneg]

theorem registered_iff {ε : ℝ} (hε : 0 < ε) (s : Bits) (j : ℕ) (T : ℝ) :
    (∃ t ∈ Set.Icc 0 T, sensor ε s j t ≠ none) ↔ 2^j ≤ T := by
  constructor
  · rintro ⟨t, ⟨ht, hT⟩, seen⟩
    exact le_trans (le_of_not_gt fun he => seen (sensor_before hε s j ht he)) hT
  · intro h
    exact ⟨2^j, ⟨by positivity, h⟩, by rw [sensor_first hε]; simp⟩

/-- Even observing every sensor continuously up to T identifies precisely
the bits whose first crossing occurs by T. -/
theorem same_history_iff {ε : ℝ} (hε : 0 < ε) (s u : Bits) (T : ℝ) :
    (∀ j t, t ∈ Set.Icc 0 T → sensor ε s j t = sensor ε u j t) ↔
      ∀ j : ℕ, 2^j ≤ T → s j = u j := by
  constructor
  · intro h j hj
    have eq := h j (2^j) ⟨by positivity, hj⟩
    rw [sensor_first hε, sensor_first hε] at eq
    exact Option.some.inj eq
  · intro h j t ht
    by_cases visible : 2^j ≤ T
    · simp only [sensor, label, h j visible]
      rfl
    · have early := lt_of_le_of_lt ht.2 (not_le.mp visible)
      rw [sensor_before hε s j ht.1 early, sensor_before hε u j ht.1 early]

/-- A time between the first crossings of pair m and pair m+1. -/
def readingTime (m : ℕ) : ℝ := (4 / 3) * 2^m

theorem reading_window (m : ℕ) :
    (2 : ℝ)^m < readingTime m ∧ readingTime m < 2^(m+1) := by
  have pos : 0 < (2 : ℝ)^m := by positivity
  rw [readingTime, pow_succ]
  constructor <;> linarith

private theorem dyadic_cos_sq (m : ℕ) :
    cos (π / 3 * 2^m)^2 = (1 / 2 : ℝ)^2 := by
  induction m with
  | zero => rw [pow_zero, mul_one, cos_pi_div_three]
  | succ m ih =>
    rw [pow_succ (2 : ℝ) m, show π / 3 * (2^m * 2) = 2 * (π / 3 * 2^m) by ring,
      cos_two_mul, ih]
    norm_num

theorem resonant_offset (ε : ℝ) {j m : ℕ} (hj : j ≤ m) :
    cos (excursion ε j (readingTime m)) = cos (ε * sin (π / 3)) := by
  have angle : π / 4 * readingTime m / 2^j = π / 3 * 2^(m-j) := by
    rw [div_eq_iff (by positivity), readingTime]
    calc
      _ = π / 3 * 2^m := by ring
      _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  have mag : |sin (π / 3 * 2^(m-j))| = |sin (π / 3)| := by
    rw [abs_sin_eq_sqrt_one_sub_cos_sq, abs_sin_eq_sqrt_one_sub_cos_sq,
      dyadic_cos_sq, cos_pi_div_three]
  calc
    _ = cos |excursion ε j (readingTime m)| := (cos_abs _).symm
    _ = cos |ε * sin (π / 3)| := by rw [excursion, angle, abs_mul, mag, abs_mul]
    _ = _ := cos_abs _

/-- Pointwise perfection at fixed time does not extend uniformly in time.
At these increasing deadlines the first m+1 pairs have all crossed, yet
their mean stays at exactly the same value strictly below one. -/
theorem diagonal {ε : ℝ} (hε : 0 < ε) (hsmall : ε < π / 2) (s : Bits) (m : ℕ) :
    along ε s (m+1) (readingTime m) = cos (ε * sin (π / 3)) ∧
      cos (ε * sin (π / 3)) < 1 := by
  constructor
  · rw [along_eq]
    have all : (∑ j ∈ range (m+1), cos (excursion ε j (readingTime m))) =
        ∑ _j ∈ range (m+1), cos (ε * sin (π / 3)) := by
      apply sum_congr rfl
      intro j hj
      exact resonant_offset ε (j := j) (m := m) (Nat.le_of_lt_succ (mem_range.mp hj))
    have nz : ((m+1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [all, sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ nz]
  · have pos : 0 < sin (π / 3) :=
      sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])
    have upper : ε * sin (π / 3) ≤ π :=
      (mul_le_of_le_one_right hε.le (sin_le_one _)).trans (by linarith [pi_pos])
    exact (cos_lt_cos_of_nonneg_of_le_pi le_rfl upper (mul_pos hε pos)).trans_eq cos_zero

end
end DeepThought.CoherentPairs
