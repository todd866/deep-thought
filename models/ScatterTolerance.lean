import ScatterJoint
import ScatterRotation

/-! In the cube experiment, keep the full analogue history and global
energy exact. Allow a separate absolute error in each incoming squared
amplitude. We classify when two fully calibrated alternatives can be
joined through this enlarged set. -/
namespace DeepThought.ScatterTolerance
open ScatterLine ScatterGate ScatterCube ScatterSplit ScatterRotation
noncomputable section
abbrev Word := ℕ → Bool

def band (p : Cube) (ε : ℕ → ℝ) : Set (State Bool) :=
  {s | s ∈ ScatterLevel.level (seed p) (178/3) ∧
    ∀ n, |ScatterGate.sq (s.2.1 n) - (1/4 : ℝ)^n| ≤ ε n}

def μ (p : Cube) := means (tape p)
def barrier (p : Cube) (n : ℕ) := 2*(μ p n)^2

theorem deviation {s : State Bool} {p : Cube} (h : Same s (seed p)) (n : ℕ) :
    |ScatterGate.sq (s.2.1 n) - (1/4 : ℝ)^n| =
      2 * |(avg (s.2.1 n))^2 - (μ p n)^2| := by
  have hc : err (s.2.1 n) = err (tape p n) := ((ScatterFibre.both_iff _ _).mp h).2.1 n
  rw [← cell p n, split_sq (s.2.1 n), split_sq (tape p n), hc, add_sub_add_right_eq_sub,
    ← mul_sub, abs_mul]
  norm_num [μ, means]

theorem cap (p : Cube) (n : ℕ) : barrier p n ≤ (1/4 : ℝ)^n := by
  have h : 0 ≤ ScatterGate.sq (err (tape p n)) := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← cell p n, split_sq]
  norm_num [barrier, μ, means]
  exact h

theorem measured (p : Cube) (b : Word) :
    extract (ScatterBlind.seed p b) = (signed (μ p) b, 0) := by
  apply Prod.ext
  · funext n
    cases hb : b n <;> simp [extract, ScatterBlind.seed, means, ScatterBlind.tape, signed, μ, avg, hb]
    ring
  · funext n
    simp [extract, means, ScatterBlind.seed, avg]

private theorem record (p : Cube) (b : Word) :
    put (seed p) (signed (μ p) b, 0) = ScatterBlind.seed p b := by
  rw [← measured]
  exact recover (ScatterBlind.history p b)

private theorem budget_eq (p : Cube) :
    ScatterLevel.excess (seed p) (178/3) = ScatterShell.mass (μ p) := by
  have h := decomposition (budget p).1
  have he : (extract (seed p)).2 = 0 := by funext n; simp [extract, seed, means, avg]
  rw [(budget p).2, he, ScatterShell.mass_zero, add_zero] at h
  unfold ScatterLevel.excess
  apply (div_eq_iff (by norm_num : (Fintype.card Bool : ℝ) ≠ 0)).mpr
  change _ = ScatterShell.mass (extract (seed p)).1 * _
  linarith

theorem necessary {p : Cube} {b c : Word} {ε : ℕ → ℝ}
    (h : JoinedIn (band p ε) (ScatterBlind.seed p b) (ScatterBlind.seed p c))
    (n : ℕ) (hne : b n ≠ c n) : barrier p n ≤ ε n := by
  obtain ⟨γ, hγ⟩ := h
  let f := fun t => (extract (γ t)).1 n
  have hf : Continuous f := (continuous_apply n).comp
    (continuous_fst.comp (continuous_extract.comp γ.continuous))
  have h0 : f 0 = signed (μ p) b n := by simp [f, measured]
  have h1 : f 1 = signed (μ p) c n := by simp [f, measured]
  have flip : f 0 = -f 1 := by
    rw [h0, h1]
    cases eb : b n <;> cases ec : c n <;> simp [signed, eb, ec] at hne ⊢
  have hz : 0 ∈ Set.range f := by
    rcases le_total (f 0) 0 with hle | hle
    · exact intermediate_value_univ 0 1 hf ⟨hle, by linarith⟩
    · exact intermediate_value_univ 1 0 hf ⟨by linarith, hle⟩
  obtain ⟨t, ht⟩ := hz
  change avg ((γ t).2.1 n) = 0 at ht
  have bound := (hγ t).2 n
  rw [deviation (hγ t).1.1, ht] at bound
  simpa [barrier, abs_of_nonneg (sq_nonneg (μ p n))] using bound

theorem joined_iff (p : Cube) (b c : Word) {ε : ℕ → ℝ} (he : ∀ n, 0 ≤ ε n) :
    JoinedIn (band p ε) (ScatterBlind.seed p b) (ScatterBlind.seed p c) ↔
      ∀ n, b n ≠ c n → barrier p n ≤ ε n := by
  refine ⟨necessary, fun h => ?_⟩
  let f := fun t => put (seed p) (turn (μ p) b c t)
  have hc : Continuous f := (continuous_put _).comp (continuous_turn _ _ _)
  have h0 : f 0 = ScatterBlind.seed p b := by unfold f; rw [start, record]
  have h1 : f 1 = ScatterBlind.seed p c := by unfold f; rw [finish, record]
  refine ⟨⟨⟨f, hc⟩, h0, h1⟩, fun t => ?_⟩
  change f t ∈ band p ε
  constructor
  · rw [ScatterLevel.level_eq (budget p).1, budget_eq]
    exact ⟨_, mem (means_finite (budget p).1.1) b c t, rfl⟩
  · intro n
    have same : Same (f t) (seed p) := ScatterSplit.visible _ _
    rw [deviation same]
    change 2 * |((extract (put (seed p) (turn (μ p) b c t))).1 n)^2 - (μ p n)^2| ≤ _
    rw [readback]
    apply le_trans (mul_le_mul_of_nonneg_left (bound (μ p) b c t n) (by norm_num : (0:ℝ) ≤ 2))
    split
    · simpa using he n
    · exact h n (by assumption)

theorem finite_resolution (p : Cube) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ b c : Word, (∀ n < N, b n = c n) →
      JoinedIn (band p (fun _ => δ)) (ScatterBlind.seed p b) (ScatterBlind.seed p c) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  obtain ⟨N, hN⟩ := (h.eventually (gt_mem_nhds hd)).exists_forall_of_atTop
  refine ⟨N, fun b c hb => (joined_iff _ _ _ (fun _ => hd.le)).mpr fun n hn => ?_⟩
  exact (cap p n).trans (hN n (le_of_not_gt (fun lt => hn (hb n lt)))).le

theorem floor (p : Cube) (n : ℕ) : (1/2 : ℝ) * (1/4 : ℝ)^n ≤ barrier p n := by
  have ha : 0 ≤ tape p n false := by
    have h := (p n).property.1
    simp only [tape, ScatterArc.arc, Bool.false_eq_true, ↓reduceIte]
    positivity
  have hb : 0 ≤ tape p n true := by
    simp only [tape, ScatterArc.arc, ↓reduceIte]
    positivity
  rw [← cell p n]
  norm_num [ScatterGate.sq, barrier, μ, means, avg]
  linarith [mul_nonneg ha hb]

/-- A uniform relative error strictly below one half preserves every
separation between the originally exact sign choices. -/
theorem relative (p : Cube) (b c : Word) {r : ℝ} (hr : 0 ≤ r) (lt : r < 1/2) :
    JoinedIn (band p (fun n => r*(1/4 : ℝ)^n)) (ScatterBlind.seed p b) (ScatterBlind.seed p c)
      ↔ b = c := by
  rw [joined_iff p b c (fun _ => by positivity)]
  constructor
  · intro h
    funext n
    by_contra ne
    exact (mul_lt_mul_of_pos_right lt (by positivity : 0 < (1/4 : ℝ)^n)).not_ge
      ((floor p n).trans (h n ne))
  · rintro rfl n hn
    exact (hn rfl).elim

/-- The half threshold is attained at the all-zero setting. -/
theorem boundary (b c : Word) :
    JoinedIn (band 0 (fun n => (1/2 : ℝ)*(1/4 : ℝ)^n)) (ScatterBlind.seed 0 b)
      (ScatterBlind.seed 0 c) := by
  refine (joined_iff 0 b c (fun _ => by positivity)).mpr fun n _ => ?_
  rw [← cell 0 n]
  have hz : tape 0 n false = 0 := by simp [tape, ScatterArc.arc]
  norm_num [ScatterGate.sq, barrier, μ, means, avg, hz]
  linarith

end
end DeepThought.ScatterTolerance
