import ScatterBand

/-! The displayed circle itself becomes nullhomotopic precisely at the
upper cutoff. This tests the same family in the larger compatible set. -/
namespace DeepThought.ScatterUnwind
open ScatterCube ScatterScans ScatterTriple ScatterBand
noncomputable section

variable {p : Cube} {k : ℕ} {δ : ℝ}

theorem protected_turn (lo : low p k ≤ δ) (hi : δ < high p k) :
    ¬ ∃ c, (turn lo).Homotopic (ContinuousMap.const _ c) := by
  rintro ⟨c, h⟩
  have lift := (ContinuousMap.Homotopic.refl (phase hi)).comp h
  have e : (phase hi).comp (turn lo) = ContinuousMap.id Circle :=
    ContinuousMap.ext (recover lo hi)
  rw [e] at lift
  apply ScatterWinding.circle_not_contractible
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨phase hi c, lift⟩

def load (p : Cube) (k : ℕ) (t : unitInterval) := (1-t.val)*turnLoad p k

theorem load_mem (p : Cube) (k : ℕ) (t : unitInterval) :
    load p k t ∈ Set.Icc 0 (turnLoad p k) := by
  have h := (turn_pos p k).le
  exact ⟨mul_nonneg (sub_nonneg.mpr t.property.2) h,
    mul_le_of_le_one_left h (sub_le_self _ t.property.1)⟩

theorem fill (lo : low p k ≤ δ) (hi : high p k ≤ δ) :
    ∃ c, (turn lo).Homotopic (ContinuousMap.const _ c) := by
  have mem (t : unitInterval) (z : Circle) : state p k (load p k t) z ∈ both p δ δ :=
    ScatterTripleBudget.fits (load_mem p k t) ((sub_le_self _ (load_mem p k t).1).trans hi) lo z
  let c : ↥(both p δ δ) := ⟨state p k 0 1, centre_mem hi 1⟩
  refine ⟨c, ⟨{ toFun := fun x => ⟨_, mem x.1 x.2⟩
                continuous_toFun := ?_
                map_zero_left := ?_
                map_one_left := ?_ }⟩⟩
  · have hc : Continuous (fun x : unitInterval × Circle => (load p k x.1, x.2)) := by
      unfold load
      fun_prop
    exact ((continuous_state p k).comp hc).subtype_mk _
  · intro z
    apply Subtype.ext
    change state p k (load p k 0) z = state p k (turnLoad p k) z
    simp [load]
  · intro z
    apply Subtype.ext
    change state p k (load p k 1) z = state p k 0 1
    rw [show load p k 1 = 0 by simp [load], state, vanish]
    rfl

theorem iff_cutoff (lo : low p k ≤ δ) :
    (∃ c, (turn lo).Homotopic (ContinuousMap.const _ c)) ↔ high p k ≤ δ :=
  ⟨fun h => le_of_not_gt (fun lt => protected_turn lo lt h), fill lo⟩

theorem zero_dial (k : ℕ) :
    low 0 k = (15/32 : ℝ) * high 0 k ∧
    high 0 k = (1/2 : ℝ) * (1/4 : ℝ)^(k+2) := by
  unfold low high
  rw [ScatterLoads.zero_dial, ScatterLoads.zero_dial, pow_add, pow_add]
  constructor <;> ring

theorem example_two (δ : ℝ) :
    FullPhase 0 0 δ ↔ 15/1024 ≤ δ ∧ δ < 1/32 := by
  rw [sharp, (zero_dial 0).1, (zero_dial 0).2]
  norm_num

end
end DeepThought.ScatterUnwind
