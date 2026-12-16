import CycleHorizon

/-! Exact deterministic distinguishability on the unit-inertia experiment.
The observer gets every closing sine channel on [0,T]. Each sample can
have its own error in the closed interval [−ε,ε]. -/
namespace DeepThought.CycleCapacity
open Real CycleTower CycleHorizon CycleObservation CycleEnergy
noncomputable section

def Visible (T ε : ℝ) (j : ℕ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ ε < |sin (2 * π * (t * scale j))|

def Compatible (T ε : ℝ) (a b : Bits) : Prop :=
  ∃ r : ℕ → ℝ → ℝ, ∀ j t, 0 ≤ t → t ≤ T →
    |sine a j t - r j t| ≤ ε ∧ |sine b j t - r j t| ≤ ε

theorem sign_formula (a : Bits) (j : ℕ) (t : ℝ) :
    sine a j t = if a j then -sin (2 * π * (t * scale j)) else sin (2 * π * (t * scale j)) := by
  rw [sine, retime]
  change (closing a j (t * scale j) : ℂ).im = _
  rw [closing_formula]
  cases a j <;> simp only [Bool.false_eq_true, ↓reduceIte, Circle.coe_inv_eq_conj,
    Complex.conj_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- Overlap is an equivalence relation for this binary family. A common
log uses the true signal on shared bits and zero on differing bits. -/
theorem compatible_iff {T ε : ℝ} (he : 0 ≤ ε) (a b : Bits) :
    Compatible T ε a b ↔ ∀ j, Visible T ε j → a j = b j := by
  constructor
  · rintro ⟨r, hr⟩ j ⟨t, ht, ht', vis⟩
    obtain ⟨h, k⟩ := hr j t ht ht'
    rw [sign_formula, abs_le] at h k
    by_contra ne
    apply (not_le.mpr vis)
    cases ha : a j <;> cases hb : b j <;>
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, not_true_eq_false] at ne h k <;>
      (rw [abs_le]; constructor <;> linarith)
  · intro agree
    refine ⟨fun j t => if a j = b j then sine a j t else 0, ?_⟩
    intro j t ht ht'
    by_cases same : a j = b j
    · simp [same, sign_formula, he]
    · have small : |sin (2 * π * (t * scale j))| ≤ ε :=
        le_of_not_gt (fun h => same (agree j ⟨t, ht, ht', h⟩))
      simp only [ite_eq_right same, sign_formula]
      cases a j <;> cases b j <;> simp [small]

theorem slower (j : ℕ) : 2 * scale (j+1) ≤ scale j := by
  have h : length j < length (j+1) := increasing (Nat.lt_succ_self j)
  have hw : width j ≤ width (j+1) := by unfold width; omega
  have den : (width j : ℝ) + 1 ≤ width (j+1) + (1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hw
  unfold scale inertia
  rw [pow_succ, ← mul_div_assoc, show 2 * ((1/2 : ℝ)^j * (1/2)) = (1/2 : ℝ)^j by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) den

private lemma longer {T U ε : ℝ} {j : ℕ} (h : T ≤ U) (v : Visible T ε j) :
    Visible U ε j := by
  obtain ⟨t, ht, ht', s⟩ := v
  exact ⟨t, ht, ht'.trans h, s⟩

/-- Any witness for the next ring can be replayed on the previous one
in at most half the time with exactly the same phase. -/
theorem compress {T ε : ℝ} {j : ℕ} (v : Visible (2*T) ε (j+1)) :
    Visible T ε j := by
  obtain ⟨t, ht, ht', s⟩ := v
  have hj := (scale_bounds j).1
  have hk := (scale_bounds (j+1)).1
  refine ⟨t * scale (j+1) / scale j, by positivity, (div_le_iff₀ hj).mpr ?_, ?_⟩
  · have ht0 : 0 ≤ T := by linarith
    linarith [mul_le_mul_of_nonneg_right ht' hk.le, mul_le_mul_of_nonneg_left (slower j) ht0]
  · rwa [div_mul_cancel₀ _ hj.ne']

def Prefix (T ε : ℝ) (k : ℕ) := ∀ j, Visible T ε j ↔ j < k

theorem visible_prefix {T ε : ℝ} (ht : 0 ≤ T) (he : 0 < ε) : ∃ k, Prefix T ε k := by
  classical
  obtain ⟨N, hN⟩ := finite_window ht he
  have stop : ∃ j, ¬Visible T ε j := by
    refine ⟨N, ?_⟩
    rintro ⟨t, ht, ht', s⟩
    have h := hN N le_rfl (fun _ => false) t (by rwa [abs_of_nonneg ht])
    simp only [sign_formula, Bool.false_eq_true, ↓reduceIte] at h
    exact (not_lt.mpr h.le) s
  refine ⟨Nat.find stop, fun j => ⟨?_, fun h => not_not.mp (Nat.find_min stop h)⟩⟩
  intro v
  by_contra! ge
  suffices ¬Visible T ε j from this v
  clear v
  induction j, ge using Nat.le_induction with
  | base => exact Nat.find_spec stop
  | succ j _ ih => exact fun vis => ih (compress (longer (by linarith) vis))

/-- A single k describes all pairs at this horizon. Doubling time
can reveal at most one additional independent sign. -/
theorem doubling {T ε : ℝ} (ht : 0 ≤ T) (he : 0 < ε) :
    ∃ k l : ℕ, k ≤ l ∧ l ≤ k+1 ∧
      (∀ a b, Compatible T ε a b ↔ ∀ j < k, a j = b j) ∧
      (∀ a b, Compatible (2*T) ε a b ↔ ∀ j < l, a j = b j) := by
  obtain ⟨k, hk⟩ := visible_prefix ht he
  obtain ⟨l, hl⟩ := visible_prefix (show 0 ≤ 2*T by linarith) he
  unfold Prefix at hk hl
  refine ⟨k, l, ?_, ?_, fun a b => ?_, fun a b => ?_⟩
  · by_contra! h
    exact (lt_irrefl l) ((hl l).mp (longer (by linarith) ((hk l).mpr h)))
  · by_contra! h
    exact (lt_irrefl k) ((hk k).mp (compress ((hl (k+1)).mpr h)))
  · simp only [compatible_iff he.le, hk]
  · simp only [compatible_iff he.le, hl]

/-- Exact visibility threshold. Equality permits the two closed error
intervals to touch. After a quarter turn we can use that earlier sample. -/
theorem threshold {T θ : ℝ} (ht : 0 ≤ T) (hθ : 0 ≤ θ) (hθ' : θ < π/2) (j : ℕ) :
    Visible T (sin θ) j ↔ θ < 2 * π * (T * scale j) := by
  have hj := (scale_bounds j).1
  have hπ := Real.pi_pos
  have domain : θ ∈ Set.Icc (-(π/2)) (π/2) := ⟨by linarith, hθ'.le⟩
  constructor
  · rintro ⟨t, h, tT, bigger⟩
    by_contra! small
    have low : 0 ≤ 2 * π * (t * scale j) := by positivity
    have high : 2 * π * (t * scale j) ≤ θ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right tT hj.le) two_pi_pos.le).trans small
    have d : 2 * π * (t * scale j) ∈ Set.Icc (-(π/2)) (π/2) :=
      ⟨by linarith, high.trans hθ'.le⟩
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi low (by linarith))] at bigger
    exact (not_lt.mpr (monotoneOn_sin d domain high)) bigger
  · intro big
    by_cases early : 2 * π * (T * scale j) ≤ π/2
    · have d : 2 * π * (T * scale j) ∈ Set.Icc (-(π/2)) (π/2) :=
        ⟨by linarith, early⟩
      exact ⟨T, ht, le_rfl, (strictMonoOn_sin domain d big).trans_le (le_abs_self _)⟩
    · have late : 1 / (4 * scale j) ≤ T := by
        apply (div_le_iff₀ (by positivity)).mpr
        apply le_of_mul_le_mul_left _ hπ
        linarith
      refine ⟨_, by positivity, late, ?_⟩
      rw [show 2 * π * (1 / (4 * scale j) * scale j) = π/2 by field_simp; ring]
      exact (strictMonoOn_sin domain ⟨by linarith, le_rfl⟩ hθ').trans_le (le_abs_self _)

theorem half_error {T : ℝ} (ht : 0 ≤ T) (j : ℕ) :
    Visible T (1/2) j ↔ 1 < 12*T*scale j := by
  have hπ := Real.pi_pos
  rw [← Real.sin_pi_div_six, threshold ht (by positivity) (by linarith)]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_left _ hπ.le
    linarith
  · intro h
    linarith [mul_lt_mul_of_pos_left h hπ]

theorem eventually_visible {ε : ℝ} (h : ε < 1) (j : ℕ) :
    Visible (1 / (4 * scale j)) ε j := by
  have hj := (scale_bounds j).1
  refine ⟨_, by positivity, le_rfl, ?_⟩
  rw [show 2 * π * (1 / (4 * scale j) * scale j) = π/2 by field_simp; ring,
    sin_pi_div_two, abs_one]
  exact h

end
end DeepThought.CycleCapacity
