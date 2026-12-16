import CycleObservation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A second experiment gives every rotor unit inertia. Slow the drive
of block j by a factor 2⁻ʲ divided by the number of rotors in that block.
Total kinetic energy is finite on this drive. Total inertia is infinite. -/
namespace DeepThought.CycleHorizon
open Real Filter Topology CycleBlock CycleDrive CycleEnergy CycleTower CycleObservation
noncomputable section

/-- This is an input amplitude, numerically equal to the previous model's
inertia. Here every mass in the kinetic energy sum is one. -/
def scale (j : ℕ) : ℝ := inertia j (width j)
def slow : Input := fun j i => scale j * standard j i
def unitCost (b : Bits) (j : ℕ) : ℝ :=
  ∑ i, (rate (width j) (b j) (slow j) i)^2

theorem scale_bounds (j : ℕ) : 0 < scale j ∧ scale j ≤ (1/2 : ℝ)^j := by
  unfold scale inertia
  exact ⟨by positivity, div_le_self (by positivity) (by simp)⟩

theorem scaled_rate (b : Bits) (j : ℕ) (i : Fin (width j+1)) :
    rate (width j) (b j) (slow j) i =
      scale j * rate (width j) (b j) (standard j) i := by
  induction i using Fin.lastCases with
  | cast k => rw [other_rate, other_rate]; unfold slow; ring
  | last => rw [last_rate, last_rate]; cases b j <;> simp [slow] <;> ring

/-- At unit inertia the cost is s² times the sum of squared original
rates. In the earlier experiment the cost was s times that sum. -/
theorem unit_cost (b : Bits) (j : ℕ) :
    unitCost b j = scale j * cost j (width j) (b j) (standard j) := by
  unfold unitCost cost
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scaled_rate]
  unfold scale
  ring

private lemma bounded (b : Bits) (j : ℕ) :
    0 < unitCost b j ∧ unitCost b j ≤ cost j (width j) (b j) (standard j) := by
  rw [unit_cost, standard, test_cost _ _ _ (le_trans (by decide) (width_bound j))]
  have hs := (scale_bounds j).1
  have hi : 0 < inertia j (width j) := hs
  have h1 : scale j ≤ 1 :=
    (scale_bounds j).2.trans (pow_le_one₀ (by norm_num) (by norm_num))
  exact ⟨by positivity, mul_le_of_le_one_left (by positivity) h1⟩

theorem finite_energy (a b : Bits) :
    Summable (unitCost a) ∧ 0 < ∑' j, unitCost a j ∧
      (∑' j, unitCost a j) ≤ 4 ∧ (∑' j, unitCost a j) = ∑' j, unitCost b j := by
  have hs := (budget width a standard
    (fun j => (test_input (width j) (le_trans (by decide) (width_bound j))).2.2)).1
  have ha := Summable.of_nonneg_of_le (fun j => (bounded a j).1.le)
    (fun j => (bounded a j).2) hs
  refine ⟨ha, ha.tsum_pos (fun j => (bounded a j).1.le) 0 (bounded a 0).1,
    (ha.tsum_le_tsum (fun j => (bounded a j).2) hs).trans (equal_energy a b).2.1, ?_⟩
  apply tsum_congr
  intro j
  have hw : 1 ≤ width j := le_trans (by decide) (width_bound j)
  rw [unit_cost, unit_cost, standard, test_cost _ _ _ hw, test_cost _ _ _ hw]

theorem retime (b : Bits) (t : ℝ) (u : State) (j : ℕ) :
    evolve b slow t u j = evolve b standard (t * scale j) u j := by
  funext i
  simp only [evolve, drive_formula, scaled_rate, mul_assoc]

theorem same_real (a b : Bits) (t : ℝ) (j : ℕ) (i : Fin (width j+1)) :
    (evolve a slow t 1 j i : ℂ).re = (evolve b slow t 1 j i : ℂ).re := by
  rw [retime, retime]
  exact congrFun (congrFun (congrFun (same_record a b) (t * scale j)) j) i

def sine (b : Bits) (j : ℕ) (t : ℝ) : ℝ :=
  (evolve b slow t 1 j (Fin.last (width j)) : ℂ).im

theorem delayed_read (b : Bits) (j : ℕ) :
    sine b j (1 / (4 * scale j)) = if b j then -1 else 1 := by
  have h := (scale_bounds j).1
  rw [sine, retime, show 1 / (4 * scale j) * scale j = 1/4 by field_simp]
  exact read_sign b j

/-- Even observing every closing rotor throughout a bounded real interval
permits the zero sine trace on the tail, under any fixed positive error.
The same cutoff works for all sign choices. -/
theorem finite_window {T ε : ℝ} (ht : 0 ≤ T) (he : 0 < ε) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ b : Bits, ∀ t : ℝ, |t| ≤ T → |sine b j t| < ε := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (2 * π * T)
  rw [mul_zero] at h
  obtain ⟨N, hn⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds he))
  refine ⟨N, fun j hj b t bound => ?_⟩
  have hjp := (scale_bounds j).1
  have signal : |sine b j t| = |Real.sin (2 * π * (t * scale j))| := by
    rw [sine, retime]
    change |(closing b j (t * scale j) : ℂ).im| = _
    rw [closing_formula]
    cases b j <;> simp only [Bool.false_eq_true, ↓reduceIte, Circle.coe_inv_eq_conj,
      Complex.conj_im, abs_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [signal]
  refine lt_of_le_of_lt Real.abs_sin_le_abs (lt_of_le_of_lt ?_ (hn j hj))
  rw [← mul_assoc, abs_mul, abs_mul, abs_of_pos hjp, abs_of_pos Real.two_pi_pos]
  exact mul_le_mul (mul_le_mul_of_nonneg_left bound Real.two_pi_pos.le)
    (scale_bounds j).2 hjp.le (by positivity)

end
end DeepThought.CycleHorizon
