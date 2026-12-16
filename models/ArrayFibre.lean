import ArrayLine
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Hausdorff

/-! In the product topology every complete two-sided observation leaves
a whole Cantor space of initial states. Even a silent trace has this fibre. -/
namespace DeepThought.ArrayFibre
open ArrayIntegral ArrayLine
noncomputable section

theorem xor_cont {X : Type*} [TopologicalSpace X] {f g : X → Bool}
    (a : Continuous f) (b : Continuous g) : Continuous fun x => f x ^^ g x :=
  (continuous_of_discreteTopology (f := fun p : Bool × Bool => p.1 ^^ p.2)).comp (a.prodMk b)

theorem forward : Continuous ArrayLine.next := by
  apply continuous_pi
  intro j
  exact (continuous_apply j).snd.prodMk
    (xor_cont (continuous_apply (j-1)).fst (continuous_apply (j-1)).snd)

theorem reverse : Continuous ArrayLine.prev := by
  apply continuous_pi
  intro j
  exact (xor_cont (continuous_apply (j+1)).snd (continuous_apply j).fst).prodMk
    (continuous_apply j).fst

theorem all_time (t : ℤ) : Continuous (fun x => run x t) := by
  induction t with
  | zero => simp only [now]; exact continuous_id
  | succ k ih => simp only [tick]; exact forward.comp ih
  | pred k ih => simp only [untick]; exact reverse.comp ih

theorem record (j t : ℤ) : Continuous (fun x => history x j t) :=
  ((continuous_apply j).comp (all_time t)).snd

theorem joint : Continuous (ArrayLine.split : Space → Stream × Bits) :=
  (continuous_pi (fun t => record 0 t)).prodMk
    (continuous_pi (fun k => record (-(k:ℤ)-1) 0))

def coordinates : Space ≃ₜ Stream × Bits := joint.homeoOfEquivCompactToT2

def fibre (s : Stream) : {x : Space // history x 0 = s} ≃ₜ Bits where
  toFun x := (coordinates x.val).2
  invFun b := ⟨coordinates.symm (s,b),congrArg Prod.fst (coordinates.apply_symm_apply (s,b))⟩
  left_inv x := by
    apply Subtype.ext
    change coordinates.symm (s,(coordinates x.val).2) = x.val
    have hx : (coordinates x.val).1 = s := x.property
    exact (congrArg (fun p => coordinates.symm (p,(coordinates x.val).2)) hx.symm).trans
      (coordinates.symm_apply_apply x.val)
  right_inv b := congrArg Prod.snd (coordinates.apply_symm_apply (s,b))
  continuous_toFun := (coordinates.continuous.comp continuous_subtype_val).snd
  continuous_invFun := (coordinates.symm.continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _

theorem exact_fibre (s : Stream) :
    ∃ e : {x : Space // history x 0 = s} ≃ₜ Bits,
      ∀ x k, e x k = (x.val (-(k:ℤ)-1)).2 := by
  refine ⟨fibre s,fun x k => ?_⟩
  change (run x.val 0 (-(k:ℤ)-1)).2 = _
  rw [now]

end
end DeepThought.ArrayFibre
