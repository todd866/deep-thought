import ScatterTailBound
import ScatterWinding

/-! Compare the very same family of candidate initial states when
the first scan is exact and when both scans have positive tolerances.
Only the ambient set in which deformations are allowed changes. -/
namespace DeepThought.ScatterTailContrast
open ScatterCube ScatterPairs ScatterResolution ScatterScans ScatterSplit ScatterTailBound
noncomputable section

def family (p : Cube) (N : ℕ) (z : Torus) := ScatterTorus.realise p (delay N z)

theorem exact_first (p : Cube) {β : ℝ} {N : ℕ} (hn : 2 ≤ N) (hb : 0 < β)
    (small : ∀ n ≥ N, (1/4 : ℝ)^n ≤ β) :
    ∃ f : C(Torus, ↥(relaxed p β)), (∀ z, (f z).val = family p N z) ∧
      ¬ ∃ c, f.Homotopic (ContinuousMap.const _ c) := by
  let f : C(Torus, ↥(relaxed p β)) :=
    ⟨fun z => ⟨family p N z, delayed p z hn hb.le small⟩,
      ((ScatterTorus.continuous_realise p).comp (continuous_delay N)).subtype_mk _⟩
  let diag : C(Circle, Torus) :=
    ⟨fun z _ => z, continuous_pi fun _ => continuous_id⟩
  let g : C(↥(relaxed p β), Circle) :=
    ⟨fun s => restore p β N s 0, (continuous_apply 0).comp (restore p β N).continuous⟩
  have e : g.comp (f.comp diag) = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro z
    change (ScatterTorus.classify p).symm (ScatterTorus.classify p (delay N (diag z))) (0+N) = z
    rw [Homeomorph.symm_apply_apply, delay, ite_eq_right (by omega)]
    rfl
  refine ⟨f, fun _ => rfl, ?_⟩
  rintro ⟨c, hc⟩
  have h := (ContinuousMap.Homotopic.refl g).comp (hc.comp (ContinuousMap.Homotopic.refl diag))
  rw [e] at h
  exact ScatterWinding.circle_not_contractible
    ((contractible_iff_id_nullhomotopic _).mpr ⟨g c, h⟩)

theorem fill_tail (p : Cube) {α β : ℝ} {N : ℕ} (hn : 2 ≤ N)
    (ha : amount p N ≤ α) (hb : amount p N ≤ β) :
    ∃ f : C(Torus, ↥(both p α β)), (∀ z, (f z).val = family p N z) ∧
      ∃ c, f.Homotopic (ContinuousMap.const _ c) := by
  obtain ⟨H, h0, ⟨q, h1⟩, ht⟩ := ScatterTailDisk.contraction p N
  let move : C(unitInterval × Torus, ↥(both p α β)) :=
    ⟨fun x => ⟨put (seed p) (H x), within (ht x.1 x.2) hn ha hb⟩,
      ((continuous_put _).comp H.continuous).subtype_mk _⟩
  let f : C(Torus, ↥(both p α β)) :=
    ⟨fun z => move (0, z), move.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨f, fun z => ?_, move (1, 1), ⟨{
    toFun := move
    continuous_toFun := move.continuous
    map_zero_left := fun _ => rfl
    map_one_left := ?_ }⟩⟩
  · change put (seed p) (H (0, z)) = _
    rw [h0]
    rfl
  · intro z
    apply Subtype.ext
    change put (seed p) (H (1, z)) = put (seed p) (H (1, 1))
    rw [h1, h1]

/-- At every sufficiently distant starting position the same torus
switches from an essential family to a nullhomotopic one. -/
theorem contrast (p : Cube) {α β : ℝ} (ha : 0 < α) (hb : 0 < β) :
    ∃ M : ℕ, ∀ N ≥ M,
      (∃ f : C(Torus, ↥(relaxed p β)), (∀ z, (f z).val = family p N z) ∧
        ¬ ∃ c, f.Homotopic (ContinuousMap.const _ c)) ∧
      (∃ f : C(Torus, ↥(both p α β)), (∀ z, (f z).val = family p N z) ∧
        ∃ c, f.Homotopic (ContinuousMap.const _ c)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have hd : 0 < min α β / 2 := by positivity
  obtain ⟨m, hm⟩ := (h.eventually (gt_mem_nhds hd)).exists_forall_of_atTop
  refine ⟨m+2, fun N hN => ?_⟩
  have lt := hm N (by omega)
  have a := min_le_left α β
  have b := min_le_right α β
  have s := estimate p N
  refine ⟨exact_first p (by omega) hb (fun i hi => ?_), fill_tail p (by omega) (by linarith)
    (by linarith)⟩
  linarith [hm i (by omega)]

end
end DeepThought.ScatterTailContrast
