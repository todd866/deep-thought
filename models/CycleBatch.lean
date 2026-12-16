import CycleCapacity

/-! Slowing a finite initial segment to its slowest rate preserves the
unit-inertia budget and defeats a universal one-bit-per-doubling rule. -/
namespace DeepThought.CycleBatch
open Real CycleBlock CycleTower CycleDrive CycleEnergy CycleHorizon CycleObservation CycleCapacity
noncomputable section

def grouped (k : ℕ) : Input := fun j i => scale (max j k) * standard j i

def energy (k : ℕ) (b : Bits) (j : ℕ) : ℝ :=
  ∑ i, (rate (width j) (b j) (grouped k j) i)^2

private lemma decreasing : Antitone scale := by
  apply antitone_nat_of_succ_le
  intro j
  linarith [slower j, (scale_bounds (j+1)).1]

private lemma rate_eq (k : ℕ) (b : Bits) (j : ℕ) (i : Fin (width j+1)) :
    rate (width j) (b j) (grouped k j) i =
      scale (max j k) * rate (width j) (b j) (standard j) i := by
  induction i using Fin.lastCases with
  | cast l => rw [other_rate, other_rate]; unfold grouped; ring
  | last => rw [last_rate, last_rate]; cases b j <;> simp [grouped] <;> ring

/-- Only the drive changes. No individual term of the energy sum increases. -/
theorem no_extra (k : ℕ) (b : Bits) (j : ℕ) : energy k b j ≤ unitCost b j := by
  apply Finset.sum_le_sum
  intro i _
  rw [rate_eq, scaled_rate, mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (scale_bounds _).1.le (decreasing (le_max_left _ _)) _) (sq_nonneg _)

theorem budget (k : ℕ) (b : Bits) :
    Summable (energy k b) ∧ (∑' j, energy k b j) ≤ 4 := by
  obtain ⟨hs, _, bound, _⟩ := finite_energy b b
  have h := Summable.of_nonneg_of_le (fun j => Finset.sum_nonneg
    (fun i _ => sq_nonneg (rate (width j) (b j) (grouped k j) i))) (no_extra k b) hs
  exact ⟨h, (h.tsum_le_tsum (no_extra k b) hs).trans bound⟩

theorem retime_group (k : ℕ) (b : Bits) (t : ℝ) (j : ℕ) :
    evolve b (grouped k) t 1 j = evolve b standard (t * scale (max j k)) 1 j := by
  funext i
  simp only [evolve, drive_formula, rate_eq, mul_assoc]

theorem same_real (k : ℕ) (a b : Bits) (t : ℝ) (j : ℕ) (i : Fin (width j+1)) :
    (evolve a (grouped k) t 1 j i : ℂ).re = (evolve b (grouped k) t 1 j i : ℂ).re := by
  rw [retime_group, retime_group]
  exact congrFun (congrFun (congrFun (same_record a b) (t * scale (max j k))) j) i

def measured (k : ℕ) (b : Bits) (j : ℕ) (t : ℝ) : ℝ :=
  (evolve b (grouped k) t 1 j (Fin.last (width j)) : ℂ).im

theorem magnitude (k : ℕ) (b : Bits) (j : ℕ) (t : ℝ) :
    |measured k b j t| = |sin (2 * π * (t * scale (max j k)))| := by
  rw [measured, retime_group]
  change |(closing b j (t * scale (max j k)) : ℂ).im| = _
  rw [closing_formula]
  cases b j <;> simp only [Bool.false_eq_true, ↓reduceIte, Circle.coe_inv_eq_conj,
    Complex.conj_im, abs_neg, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- For any k+1 signs there is a positive T at which the zero sine
log fits *every* assignment. By 2T every one of those k+1 signs is
recoverable at the same fixed absolute error 1/2. -/
theorem burst (k : ℕ) :
    ∃ T : ℝ, 0 < T ∧
      (∀ b j t, 0 ≤ t → t ≤ T → |measured k b j t - 0| ≤ 1/2) ∧
      (∀ b j, j ≤ k → ∀ r : ℝ, |measured k b j (2*T) - r| ≤ 1/2 →
        decide (r < 0) = b j) := by
  have hp := (scale_bounds k).1
  let T := 1 / (12 * scale k)
  have pos : 0 < T := by unfold T; positivity
  have boundary : 12*T*scale k = 1 := by unfold T; field_simp
  refine ⟨T, pos, ?_, ?_⟩
  · intro b j t ht ht'
    rw [sub_zero, magnitude]
    by_contra! h
    have v : Visible T (1/2) (max j k) := ⟨t, ht, ht', h⟩
    have bad := (half_error pos.le _).mp v
    exact (not_lt.mpr ((mul_le_mul_of_nonneg_left (decreasing (le_max_right j k))
      (by positivity : 0 ≤ 12*T)).trans_eq boundary)) bad
  · intro b j hj r err
    have ang : 2 * π * (2 * T * scale k) = π/3 := by unfold T; field_simp; ring
    have exactAmp : (Circle.exp (2 * π * (2 * T * scale k)) : ℂ).im = √3 / 2 := by
      rw [ang, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_pi_div_three]
    rw [measured, retime_group, max_eq_right hj] at err
    change |(closing b j (2 * T * scale k) : ℂ).im - r| ≤ 1/2 at err
    rw [closing_formula, abs_le] at err
    have big : 1 < √3 := by
      simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 3)
    cases hb : b j
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, exactAmp] at err
      exact decide_eq_false (by linarith)
    · simp only [hb, ↓reduceIte, Circle.coe_inv_eq_conj, Complex.conj_im, exactAmp] at err
      exact decide_eq_true (by linarith)

end
end DeepThought.CycleBatch
