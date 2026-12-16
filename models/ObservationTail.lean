import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Uniform finite-coordinate approximation of a continuous readout on
a countable product of compact first-countable spaces. -/
namespace DeepThought.ObservationTail
open Filter Topology

variable {Y : Type} [PseudoMetricSpace Y]

/-- Compactness makes insensitivity to the tail uniform over all inputs. -/
theorem uniform_tail {X : ℕ → Type} [∀ j, TopologicalSpace (X j)]
    [∀ j, CompactSpace (X j)] [∀ j, FirstCountableTopology (X j)]
    (read : ((j : ℕ) → X j) → Y) (hc : Continuous read) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ z w : (j : ℕ) → X j, (∀ j < N, z j = w j) → dist (read z) (read w) < ε := by
  by_contra! bad
  choose z w same far using bad
  obtain ⟨x, φ, hs, hz⟩ := CompactSpace.tendsto_subseq z
  have hw : Tendsto (w ∘ φ) atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun j => (tendsto_pi_nhds.mp hz j).congr' ?_
    filter_upwards [hs.tendsto_atTop.eventually (eventually_gt_atTop j)] with k hk
    exact same (φ k) j hk
  have hd := ((hc.tendsto _).comp hz).dist ((hc.tendsto _).comp hw)
  rw [dist_self] at hd
  obtain ⟨k, hk⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact (not_lt.mpr (far (φ k))) hk

end DeepThought.ObservationTail
