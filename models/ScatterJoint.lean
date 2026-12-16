import ScatterExact
import ScatterLevel

/-! Hold the same entire two-sided assembly trace and the same total
squared amplitude fixed. Specifying the initial incoming cell energies
further restricts exactly the magnitudes of the hidden cell means. -/
namespace DeepThought.ScatterJoint
open ScatterGate ScatterLine ScatterCube
noncomputable section

theorem positive (p : Cube) (n : ℕ) : 0 < avg (tape p n) := by
  have lo := (p n).property.1
  have hi := (p n).property.2
  have rad : 0 < 4 - (p n).val^2 := by nlinarith
  simp only [avg, Fintype.sum_bool, tape, ScatterArc.arc, Bool.false_eq_true, ↓reduceIte]
  positivity

/-- In fact the first cell alone carries strictly positive hidden mass. -/
theorem gap (p : Cube) : ScatterSplit.minimum (seed p) < 178/3 := by
  have hm : 0 < ScatterShell.mass (ScatterSplit.extract (seed p)).1 := by
    refine lt_of_le_of_ne (ScatterShell.mass_nonneg _) ?_
    intro e
    have hz := (ScatterShell.mass_eq_zero (ScatterSplit.means_finite (budget p).1.1)).mp e.symm
    exact (positive p 0).ne' (congrFun hz 0)
  rw [← (budget p).2, ScatterSplit.decomposition (budget p).1]
  exact lt_add_of_pos_right _ (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg hm (ScatterShell.mass_nonneg _)))

theorem noncompact (p : Cube) : ¬ IsCompact (ScatterLevel.level (seed p) (178/3)) :=
  ScatterLevel.noncompact (budget p).1 (gap p)

theorem contractible (p : Cube) : ContractibleSpace ↥(ScatterLevel.level (seed p) (178/3)) :=
  ScatterLevel.contractible (budget p).1 (gap p).le

theorem universal (p : Cube) (X : Type*) [MetricSpace X] [TopologicalSpace.SeparableSpace X] :
    ∃ f : X → ↥(ScatterLevel.level (seed p) (178/3)), Topology.IsEmbedding f :=
  ScatterLevel.universal (budget p).1 (gap p) X

/-- The record fixes the centred signal. The calibration of a cell
therefore fixes its squared mean and leaves its sign free. -/
theorem calibrated (s : State Bool) (p : Cube) (h : ScatterSplit.Same s (seed p)) (n : ℕ) :
    ScatterGate.sq (s.2.1 n) = (1/4 : ℝ)^n ↔
      (avg (s.2.1 n))^2 = (avg (tape p n))^2 := by
  have eq : err (s.2.1 n) = err (tape p n) :=
    ((ScatterFibre.both_iff s (seed p)).mp h).2.1 n
  rw [← cell p n, split_sq (s.2.1 n), split_sq (tape p n), eq, add_left_inj,
    mul_right_inj' (by norm_num : (Fintype.card Bool : ℝ) ≠ 0)]

def profile (p : Cube) : Set (State Bool) :=
  {s | s ∈ ScatterLevel.level (seed p) (178/3) ∧
    ∀ n, ScatterGate.sq (s.2.1 n) = (1/4 : ℝ)^n}

theorem means_iff (s : State Bool) (p : Cube) :
    s ∈ profile p ↔ s ∈ ScatterLevel.level (seed p) (178/3) ∧
      ∀ n, (avg (s.2.1 n))^2 = (avg (tape p n))^2 := by
  exact and_congr_right fun h => forall_congr' (calibrated s p h.1)

/-- The future-only calibrated fibre already fixes the entire past. -/
theorem profile_eq (p : Cube) : profile p = ScatterExact.fibre p := by
  ext s
  constructor
  · rintro ⟨⟨h, hf, he⟩, cells⟩
    exact ⟨hf, he, cells, h.1⟩
  · intro h
    exact ⟨⟨⟨h.2.2.2, ScatterExact.same_past h⟩, h.1, h.2.1⟩, h.2.2.1⟩

theorem cantor (p : Cube) : Nonempty ((ℕ → Bool) ≃ₜ ↥(profile p)) := by
  rw [profile_eq]
  exact ScatterExact.cantor p

theorem strict (p : Cube) : profile p ⊂ ScatterLevel.level (seed p) (178/3) := by
  have hc : IsCompact (profile p) := by
    rw [profile_eq, ← ScatterExact.full]
    exact isCompact_range (ScatterBlind.embedding p).continuous
  have sub : profile p ⊆ ScatterLevel.level (seed p) (178/3) := fun _ h => h.1
  exact ⟨sub, fun h => noncompact p ((Set.Subset.antisymm sub h) ▸ hc)⟩

end
end DeepThought.ScatterJoint
