import ScatterJoint
import ScatterPrefix
import ScatterComponents

/-! A fixed two-sided analogue history and fixed total squared amplitude.
Each new calibration supplies one additional incoming cell's squared
amplitude, starting at the junction. The number of connected components
doubles at every finite step. The intersection is a Cantor space. -/
namespace DeepThought.ScatterCalibration
open ScatterGate ScatterLine ScatterSplit ScatterCube ScatterShell ScatterSplice ScatterPrefix
noncomputable section

def states (p : Cube) (N : ℕ) : Set (State Bool) :=
  {s | s ∈ ScatterLevel.level (seed p) (178/3) ∧
    ∀ i : Fin N, ScatterGate.sq (s.2.1 i.val) = (1/4 : ℝ)^i.val}

def readings (p : Cube) (N : ℕ) := front N (means (tape p))

def remaining (p : Cube) (N : ℕ) := rest (readings p N) (ScatterLevel.excess (seed p) (178/3))

theorem positive (p : Cube) (N : ℕ) : 0 < remaining p N := by
  have hp := budget p
  have hf := means_finite hp.1.1
  have he : ScatterLevel.excess (seed p) (178/3) = mass (means (tape p)) := by
    have de := decomposition hp.1
    rw [hp.2] at de
    have hz : (extract (seed p)).2 = 0 := by funext n; simp [extract, seed, means, avg]
    rw [hz, mass_zero, add_zero] at de
    unfold ScatterLevel.excess
    apply (div_eq_iff (by norm_num : (Fintype.card Bool : ℝ) ≠ 0)).mpr
    change (178:ℝ)/3 - _ = mass (extract (seed p)).1 * _
    linarith
  have ht := (finite_tail_iff N (means (tape p))).mpr hf
  have hi : 0 < mass (ScatterSplice.tail N (means (tape p))) := by
    have h : 0 < ScatterSplice.tail N (means (tape p)) 0 := ScatterJoint.positive p (N+0)
    exact (pow_pos h 2).trans_le (Summable.le_tsum ht 0 (fun _ _ => sq_nonneg _))
  unfold remaining rest readings
  rw [he, mass_split N (v := means (tape p)) hf, add_sub_cancel_left]
  exact hi

theorem states_eq (p : Cube) (N : ℕ) : states p N =
    put (seed p) '' slice (readings p N) (ScatterLevel.excess (seed p) (178/3)) := by
  ext s
  constructor
  · rintro ⟨h, hm⟩
    have ht := h.1
    rw [ScatterLevel.level_eq (budget p).1] at h
    obtain ⟨a, ha, rfl⟩ := h
    refine ⟨a, ⟨ha, fun i => ?_⟩, rfl⟩
    have hc := (ScatterJoint.calibrated _ _ ht i.val).mp (hm i)
    change (avg (write (tape p) a.1 i.val))^2 = _ at hc
    rw [read_write] at hc
    exact hc
  · rintro ⟨a, ⟨ha, hm⟩, rfl⟩
    constructor
    · rw [ScatterLevel.level_eq (budget p).1]
      exact ⟨a, ha, rfl⟩
    intro i
    apply (ScatterJoint.calibrated _ _ (ScatterSplit.visible _ _) _).mpr
    change (avg (write (tape p) a.1 i.val))^2 = _
    rw [read_write]
    exact hm i

def classify (p : Cube) (N : ℕ) :
    ↥(states p N) ≃ₜ ((Fin N → Bool) × ↥(shell (remaining p N))) :=
  (Homeomorph.setCongr (states_eq p N)).trans
    (((ScatterLevel.put_embedding (seed p)).isEmbedding.homeomorphImage _).symm.trans
      (ScatterPrefix.classify (a := readings p N) (fun i => ScatterJoint.positive p i.val) _).symm)

theorem count (p : Cube) (N : ℕ) : Nat.card (ConnectedComponents ↥(states p N)) = 2^N :=
  ScatterComponents.count (positive p N).le (classify p N)

theorem stricter (p : Cube) (N : ℕ) : states p (N+1) ⊂ states p N := by
  have h : states p (N+1) ⊆ states p N :=
    fun _ h => ⟨h.1, fun i => h.2 i.castSucc⟩
  refine ⟨h, fun rev => ?_⟩
  have he := Set.Subset.antisymm h rev
  have e := count p (N+1)
  rw [he, count, pow_succ] at e
  have : 0 < (2:ℕ)^N := by positivity
  omega

theorem intersection (p : Cube) : (⋂ N, states p N) = ScatterExact.fibre p := by
  rw [← ScatterJoint.profile_eq]
  ext s
  rw [Set.mem_iInter]
  exact ⟨fun h => ⟨(h 0).1, fun n => (h (n+1)).2 ⟨n, by omega⟩⟩,
    fun h _ => ⟨h.1, fun i => h.2 i.val⟩⟩

theorem cantor (p : Cube) : Nonempty ((ℕ → Bool) ≃ₜ ↥(⋂ N, states p N)) := by
  rw [intersection]
  exact ScatterExact.cantor p

end
end DeepThought.ScatterCalibration
