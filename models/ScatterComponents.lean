import ScatterContract
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.SetTheory.Cardinal.Finite

/-! The finite bit pattern labels a connected component exactly.
At fixed labels the remaining parameter is a contractible shell, including
the singleton shell at zero mass. -/

namespace DeepThought.ScatterComponents
open ScatterShell
noncomputable section

variable {X : Type} [TopologicalSpace X] {q : ℝ} (hq : 0 ≤ q) {N : ℕ}
  (h : X ≃ₜ ((Fin N → Bool) × ↥(shell q)))

/-- The first projection descends to the component space. Its inverse
selects the component of the shell's pole at each bit pattern. -/
def labels : ConnectedComponents X ≃ (Fin N → Bool) where
  toFun := (continuous_fst.comp h.continuous).connectedComponentsLift
  invFun := fun b => ConnectedComponents.mk (h.symm (b, ScatterContract.pole hq))
  left_inv := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    let _ := ScatterContract.contractible hq
    have hc : Continuous (fun y : ↥(shell q) =>
        ConnectedComponents.mk (h.symm ((h x).1, y))) :=
      ConnectedComponents.continuous_coe.comp
        (h.symm.continuous.comp (continuous_const.prodMk continuous_id))
    have eq := (isPreconnected_range hc).subsingleton
      (Set.mem_range_self (ScatterContract.pole hq)) (Set.mem_range_self (h x).2)
    change ConnectedComponents.mk (h.symm ((h x).1, ScatterContract.pole hq)) =
      ConnectedComponents.mk x
    simpa only [Prod.eta, Homeomorph.symm_apply_apply] using eq
  right_inv := by
    intro b
    change (h (h.symm (b, ScatterContract.pole hq))).1 = b
    rw [h.apply_symm_apply]

/-- With its quotient topology the component space itself is discrete. -/
def classify : ConnectedComponents X ≃ₜ (Fin N → Bool) where
  toEquiv := labels hq h
  continuous_toFun := (continuous_fst.comp h.continuous).connectedComponentsLift_continuous
  continuous_invFun := continuous_of_discreteTopology

include hq h

theorem labels_mk (x : X) :
    labels hq h (ConnectedComponents.mk x) = (h x).1 := rfl

theorem same_iff (x y : X) :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔ (h x).1 = (h y).1 :=
  (labels hq h).injective.eq_iff.symm

theorem count : Nat.card (ConnectedComponents X) = 2^N := by
  rw [Nat.card_congr (labels hq h), Nat.card_fun]
  simp

end
end DeepThought.ScatterComponents
