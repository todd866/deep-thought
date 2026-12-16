import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A small obstruction that is useful when interpreting the reversible shells.

The circle has a genuine loop invariant.  This is separate from the contractible
high-dimensional shell constructed in `ScatterContract`: a subspace can carry
nontrivial winding even when the ambient candidate space can contract around it.
-/
namespace DeepThought.ScatterWinding
noncomputable section

open AddCircle

def lap (k : ℤ) : Path (0 : AddCircle (1 : ℝ)) 0 :=
  AddCircle.zsmulLoop (p := (1 : ℝ)) 0 k

theorem lap_injective {k l : ℤ} (h : (lap k).Homotopic (lap l)) : k = l := by
  have hq : (.of (.mk (lap k)) : FundamentalGroup (AddCircle (1 : ℝ)) 0) =
      .of (.mk (lap l)) := by
    ext
    exact Path.Homotopic.Quotient.eq.mpr h
  have hw := congrArg (AddCircle.windingNumber (x := (0 : AddCircle (1 : ℝ)))) hq
  have hk : AddCircle.windingNumber (.of (.mk (lap k))) = k := by
    simpa [lap] using (AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 k)
  have hl : AddCircle.windingNumber (.of (.mk (lap l))) = l := by
    simpa [lap] using (AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 l)
  exact hk.symm.trans (hw.trans hl)

theorem addCircle_one_not_contractible :
    ¬ ContractibleSpace (AddCircle (1 : ℝ)) := by
  intro h
  have hs : SimplyConnectedSpace (AddCircle (1 : ℝ)) := inferInstance
  have hl := (simply_connected_iff_loops_nullhomotopic
    (Y := AddCircle (1 : ℝ))).mp hs
  let γ : Path (0 : AddCircle (1 : ℝ)) 0 := lap 1
  have hn : AddCircle.windingNumber (.of (.mk γ)) = 1 := by
    simpa [γ, lap] using (AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 1)
  have hnull := hl.2 0 γ
  have hq : (.of (.mk γ) : FundamentalGroup (AddCircle (1 : ℝ)) 0) = 1 := by
    rw [FundamentalGroup.one_def]
    ext
    exact Path.Homotopic.Quotient.eq.mpr hnull
  have hz : AddCircle.windingNumber (.of (.mk γ)) = 0 := by
    rw [hq]
    simp [AddCircle.windingNumber]
  rw [hn] at hz
  norm_num at hz

theorem circle_not_contractible : ¬ ContractibleSpace Circle := by
  intro h
  have h' : ContractibleSpace (AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).contractibleSpace_iff.mpr h
  exact addCircle_one_not_contractible h'

end
end DeepThought.ScatterWinding
