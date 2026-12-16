import MarkFactor
import Mathlib.Topology.Path

/-! A reliable record at every horizon may be decoded using the
horizon. Its label must separate the messages before storage begins.
A continuous preparation from a common blank cannot do that, even
when the entire memory space is disconnected. -/
namespace DeepThought.MarkWrite
open MarkReach MarkRecurrence MarkFactor
noncomputable section

variable {X : Type*} [MetricSpace X] {ι : Type*} {g : X ≃ X} {r : ℝ}

def Durable (g : X ≃ X) (r : ℝ) (write : ι → X) :=
  ∀ n, Readable (fun _ => g) (fun _ => r) write n

theorem criterion [Nonempty ι] (ret : Recurrent g) (hr : 0 < r) (write : ι → X) :
    Durable g r write ↔ Function.Injective (row g r ∘ write) := by
  constructor
  · intro d i j eq
    by_contra h
    have a : Apart g r (write i) (write j) :=
      fun n => separated (fun _ => hr) (d n) le_rfl h
    exact (sharp ret hr).mp a eq
  · intro inj n
    have left := Function.leftInverse_invFun ((push g).injective.iterate n |>.comp inj)
    refine ⟨fun x => Function.invFun ((push g)^[n] ∘ (row g r ∘ write)) (row g r x), ?_⟩
    intro i y hy
    dsimp only
    rw [follows (canonical ret hr) (x := write i) n hy]
    exact left i

/-- Only continuity in the writing time is needed. The path can be
chosen independently for each message. -/
theorem constant_on_path (ret : Recurrent g) (hr : 0 < r) {u v : X} (w : Path u v) :
    row g r v = row g r u := by
  have hc := (clopen hr (canonical ret hr) (row g r u)).preimage w.continuous
  have all := hc.eq_univ (Set.nonempty_of_mem (show (0 : unitInterval) ∈
      w ⁻¹' {x | row g r x = row g r u} by simp))
  have h := (Set.eq_univ_iff_forall.mp all) 1
  simpa using h

theorem common_blank [Nontrivial ι] (ret : Recurrent g) (hr : 0 < r)
    (m : X) (write : ι → X) (paths : ∀ i, Path m (write i)) :
    ¬ Durable g r write := by
  intro d
  obtain ⟨i,j,h⟩ := exists_pair_ne ι
  exact h ((criterion ret hr write).mp d
    ((constant_on_path ret hr (paths i)).trans (constant_on_path ret hr (paths j)).symm))

theorem collision (ret : Recurrent g) (hr : 0 < r)
    {m u v : X} (a : Path m u) (b : Path m v) :
    ∃ n, ∃ z, z ∈ visit g r u n ∧ z ∈ visit g r v n := by
  have same := (constant_on_path ret hr a).trans (constant_on_path ret hr b).symm
  by_contra h
  apply (sharp ret hr).mp _ same
  exact fun n => Set.disjoint_left.mpr fun z hu hv => h ⟨n,z,hu,hv⟩

end
end DeepThought.MarkWrite
