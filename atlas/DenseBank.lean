import PanelDensity
import BankLimit
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace DeepThought.DenseBank
open DeepThought.BankController DeepThought.BankGeometry DeepThought.PanelDensity

theorem transfer {X H : Type*} [TopologicalSpace X] [Finite H] {S : Set X}
    (good : H → Set X) (closed : ∀ h, IsClosed (good h))
    (ok : ∀ x ∈ S, ∃ h, x ∈ good h) : ∀ x ∈ closure S, ∃ h, x ∈ good h := by
  have sub : S ⊆ ⋃ h, good h := fun x hx => Set.mem_iUnion.mpr (ok x hx)
  exact fun _ hx => Set.mem_iUnion.mp (closure_minimal sub (isClosed_iUnion_of_finite closed) hx)

theorem continuous_run (l : List ℝ) : Continuous (runPulses l) := by
  induction l with
  | nil => exact continuous_id
  | cons a l ih =>
    exact ih.comp ((show Continuous (fun z : Mode => z.2) from continuous_snd).neg.prodMk (continuous_fst.sub continuous_const))

theorem closed_success (e : ℝ) (d : ℕ → List ℝ) :
    IsClosed {z : ℕ → Mode | ∀ j, Box e (runPulses (d j) (z j))} := by
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  have h := (continuous_run (d j)).comp (show Continuous (fun z : ℕ → Mode => z j) from continuous_apply j)
  unfold Box
  simp only [← Real.norm_eq_abs]
  exact (isClosed_le h.fst.norm continuous_const).inter (isClosed_le h.snd.norm continuous_const)

theorem no_saving (n bits : ℕ) (S : Set (ℕ → Mode))
    (hmatch : ∀ z : ℕ → Mode, (∀ j, Box (1/2^j) (z j)) →
      ∀ k : ℕ, ∃ w ∈ S, ∀ i < k, w i = z i)
    (drive : (Fin bits → Bool) → ℕ → List ℝ)
    (ok : ∀ z ∈ S, ∃ h, ∀ j, Box (1/2^n) (runPulses (drive h j) (z j))) :
    n*(n+1) ≤ bits := by
  classical
  have sub : {z : ℕ → Mode | ∀ j, Box (1/2^j) (z j)} ⊆ closure S :=
    subset_closure_of_prefix_matching hmatch
  have ext := transfer (fun h => {z : ℕ → Mode | ∀ j, Box (1/2^n) (runPulses (drive h j) (z j))})
    (fun h => closed_success _ (drive h)) ok
  let pick := fun z => if hz : z ∈ closure S then (ext z hz).choose else fun _ => false
  apply BankLimit.lower n bits pick drive
  intro z hz
  have hs := sub (show z ∈ {w : ℕ → Mode | ∀ j, Box (1/2^j) (w j)} from hz)
  unfold pick
  rw [dite_eq_left hs]
  exact (ext z hs).choose_spec

end DeepThought.DenseBank
