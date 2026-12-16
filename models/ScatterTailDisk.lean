import ScatterResolution
import ScatterSplice
import ScatterContract
import Mathlib.Topology.Homotopy.Contractible

/-! Deform a torus of delayed phases without changing the prefix
or the total squared amplitude in the two tails. -/

namespace DeepThought.ScatterTailDisk
open ScatterGate ScatterLine ScatterCube ScatterPairs ScatterTorus ScatterRepeat ScatterResolution ScatterSplit
open ScatterTolerance (μ)
open ScatterShell ScatterSplice
noncomputable section

abbrev TailPair (p : Cube) (N : ℕ) := ↥(shell (mass (tail N (μ p))))

def tailPair (p : Cube) (N : ℕ) (z : Torus) : Pair :=
  (tail N (spin p (delay N z)).1, tail N (spin p (delay N z)).2)

private theorem prefix_spin (p : Cube) (N : ℕ) (z : Torus) :
    front N (spin p (delay N z)).1 = front N (μ p) ∧
    front N (spin p (delay N z)).2 = 0 := by
  constructor
  · funext i
    simp [front, spin, delay, i.isLt]
  · funext i
    simp [front, spin, delay, i.isLt]

private theorem tailPair_mem (p : Cube) (N : ℕ) (z : Torus) :
    tailPair p N z ∈ shell (mass (tail N (μ p))) := by
  have h := spin_mem p (delay N z)
  have h1 := (finite_tail_iff N (spin p (delay N z)).1).mpr h.1
  have h2 := (finite_tail_iff N (spin p (delay N z)).2).mpr h.2.1
  have hm := mass_split N h.1
  have hn := mass_split N h.2.1
  have hp := prefix_spin p N z
  have hmμ := mass_split N (means_finite (budget p).1.1)
  refine ⟨h1, h2, ?_⟩
  have ht := h.2.2
  rw [hm, hn, hp.1, hp.2] at ht
  have hz : (∑ i : Fin N, ((0 : Fin N → ℝ) i)^2) = 0 := by simp
  rw [hz] at ht
  simp only [zero_add] at ht
  have hμ : mass (μ p) = (∑ i : Fin N, (front N (μ p) i)^2) + mass (tail N (μ p)) := by
    simpa [μ, ScatterCube.seed] using hmμ
  change mass (tail N (spin p (delay N z)).1) + mass (tail N (spin p (delay N z)).2) = _
  linarith

private def tailMap (p : Cube) (N : ℕ) : C(Torus, TailPair p N) where
  toFun z := ⟨tailPair p N z, tailPair_mem p N z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold tailPair
    apply Continuous.prodMk
    · exact (continuous_tail N).comp (continuous_fst.comp ((continuous_spin p).comp (continuous_delay N)))
    · exact (continuous_tail N).comp (continuous_snd.comp ((continuous_spin p).comp (continuous_delay N)))

private def spliceMap (p : Cube) (N : ℕ) : C(TailPair p N, Pair) where
  toFun x := (join (front N (μ p)) x.val.1, join (0 : Fin N → ℝ) x.val.2)
  continuous_toFun := by
    apply Continuous.prodMk
    · show Continuous (fun x : TailPair p N => join (front N (μ p)) x.val.1)
      exact (continuous_join N).comp
        (Continuous.prodMk (continuous_const : Continuous (fun _ : TailPair p N => front N (μ p))) continuous_subtype_val.fst)
    · show Continuous (fun x : TailPair p N => join (0 : Fin N → ℝ) x.val.2)
      exact (continuous_join N).comp
        (Continuous.prodMk (continuous_const : Continuous (fun _ : TailPair p N => (0 : Fin N → ℝ))) continuous_subtype_val.snd)

private theorem spliceMap_apply (p : Cube) (N : ℕ) (x : TailPair p N) :
    spliceMap p N x = (join (front N (μ p)) x.val.1, join (0 : Fin N → ℝ) x.val.2) := rfl

private theorem splice_at_zero (p : Cube) (N : ℕ) (z : Torus) :
    spliceMap p N (tailMap p N z) = spin p (delay N z) := by
  have hp := prefix_spin p N z
  apply Prod.ext <;> funext n
  · change join (front N (μ p)) (tail N (spin p (delay N z)).1) n = _
    rw [← hp.1, join_split]
  · change join (0 : Fin N → ℝ) (tail N (spin p (delay N z)).2) n = _
    rw [← hp.2, join_split]

/-- The delayed torus contracts continuously inside the fixed shell of means.
The first N incoming means remain at μ, and the first N outgoing means remain zero.
At the endpoint the tail is independent of the original phase. -/
theorem contraction (p : Cube) (N : ℕ) :
    ∃ H : C(unitInterval × Torus, Pair),
      (∀ z, H (0, z) = spin p (delay N z)) ∧
      (∃ c, ∀ z, H (1, z) = c) ∧
      (∀ (t : unitInterval) z,
        front N (H (t, z)).1 = front N (μ p) ∧
        front N (H (t, z)).2 = 0 ∧
        (tail N (H (t, z)).1, tail N (H (t, z)).2) ∈ shell (mass (tail N (μ p)))) := by
  let _ : ContractibleSpace (TailPair p N) := ScatterContract.contractible (mass_nonneg _)
  obtain ⟨c, hc⟩ := id_nullhomotopic (TailPair p N)
  let hmap := hc.comp (ContinuousMap.Homotopic.refl (tailMap p N))
  obtain ⟨F⟩ := hmap
  let H : C(unitInterval × Torus, Pair) :=
    ⟨fun tz => spliceMap p N (F (tz.1, tz.2)),
      (spliceMap p N).continuous.comp F.continuous⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z
    change spliceMap p N (F (0, z)) = _
    have hf := F.apply_zero z
    have hf' : F (0, z) = tailMap p N z := by
      simpa only [ContinuousMap.comp_apply, ContinuousMap.id_apply] using hf
    rw [hf', splice_at_zero]
  · refine ⟨spliceMap p N (c), ?_⟩
    intro z
    change spliceMap p N (F (1, z)) = _
    have hf := F.apply_one z
    have hf' : F (1, z) = c := by
      simpa only [ContinuousMap.comp_apply, ContinuousMap.const_apply] using hf
    rw [hf']
  · intro t z
    let x : TailPair p N := F (t, z)
    have hfront : front N (spliceMap p N x).1 = front N (μ p) ∧
        front N (spliceMap p N x).2 = 0 := by
      constructor
      · rw [spliceMap_apply]
        exact front_join _ _
      · rw [spliceMap_apply]
        exact front_join _ _
    have htail : (tail N (spliceMap p N x).1, tail N (spliceMap p N x).2) ∈
        shell (mass (tail N (μ p))) := by
      rw [spliceMap_apply, tail_join, tail_join]
      exact x.property
    change front N (spliceMap p N x).1 = front N (μ p) ∧
      front N (spliceMap p N x).2 = 0 ∧
      (tail N (spliceMap p N x).1, tail N (spliceMap p N x).2) ∈
        shell (mass (tail N (μ p)))
    exact ⟨hfront.1, hfront.2, htail⟩

end
end DeepThought.ScatterTailDisk
