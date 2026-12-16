import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Recurrence from compactness and distance preservation. Even infinitely
many visits to one compact set suffice. No invariant measure is required. -/
namespace DeepThought.ScatterReturn
open Filter Topology

variable {X Y : Type*} [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
  {F : X → X} {x : X} {K : Set X} {P : X → Y} {c : Y}

private theorem iter_dist (hF : Isometry F) (n : ℕ) (x y : X) :
    dist (F^[n] x) (F^[n] y) = dist x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hF.dist_eq, ih]

/-- Subtract two increasingly distant visit times whose states converge
to the same point. The resulting powers return close to the initial state. -/
theorem return_times (hF : Isometry F) (hK : IsCompact K)
    (visits : ∃ᶠ n in atTop, F^[n] x ∈ K) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ Tendsto (fun j => F^[r j] x) atTop (𝓝 x) := by
  obtain ⟨a, _, φ, mono, converge⟩ := hK.tendsto_subseq' (x := fun n => F^[n] x) visits
  let r := fun j => φ (j+j) - φ j
  have gap (j : ℕ) : j + φ j ≤ φ (j+j) := mono.add_le_nat j j
  have late : Tendsto (fun j : ℕ => j+j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right j j) tendsto_id
  refine ⟨r, tendsto_atTop_mono (fun j => ?_) tendsto_id, ?_⟩
  · exact Nat.le_sub_of_add_le (gap j)
  · have d := (converge.comp late).dist converge
    rw [dist_self] at d
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine d.congr' (Eventually.of_forall fun j => ?_)
    have eq : φ j + r j = φ (j+j) := Nat.add_sub_of_le (by have := gap j; omega)
    change dist (F^[φ (j+j)] x) (F^[φ j] x) = dist (F^[r j] x) x
    rw [← eq, Function.iterate_add_apply, iter_dist hF]

theorem late_return (hF : Isometry F) (hK : IsCompact K) (captured : ∀ n : ℕ, F^[n] x ∈ K)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n > N, dist (F^[n] x) x < ε := by
  obtain ⟨r, late, back⟩ := return_times hF hK (Frequently.of_forall captured)
  obtain ⟨j, hj, near⟩ := ((late.eventually (eventually_gt_atTop N)).and
    (Metric.tendsto_nhds.mp back ε hε)).exists
  exact ⟨r j, hj, near⟩

/-- A continuous observation with a limit already has that value at time
zero and at every subsequent step. The observation space need only be Hausdorff. -/
theorem observation_constant (hF : Isometry F) (hK : IsCompact K)
    (visits : ∃ᶠ n in atTop, F^[n] x ∈ K) (hP : Continuous P)
    (lim : Tendsto (fun n : ℕ => P (F^[n] x)) atTop (𝓝 c)) :
    ∀ k : ℕ, P (F^[k] x) = c := by
  obtain ⟨r, late, back⟩ := return_times hF hK visits
  intro k
  have shift : Tendsto (fun j => k + r j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left (r j) k) late
  have at_k := ((hP.comp (hF.continuous.iterate k)).tendsto x).comp back
  apply tendsto_nhds_unique at_k
  simpa only [Function.comp_def, Function.iterate_add_apply] using lim.comp shift

/-- Any deviation from the limiting value forces eventual escape from
each compact set, even when F has no assumed inverse on the whole space. -/
theorem escape (hF : Isometry F) (hP : Continuous P)
    (lim : Tendsto (fun n : ℕ => P (F^[n] x)) atTop (𝓝 c))
    (different : ∃ k : ℕ, P (F^[k] x) ≠ c) (hK : IsCompact K) :
    ∀ᶠ n in atTop, F^[n] x ∉ K := by
  rw [← not_frequently]
  obtain ⟨k, hk⟩ := different
  exact fun visits => hk (observation_constant hF hK visits hP lim k)

theorem compact_orbit [CompactSpace X] (hF : Isometry F) (hP : Continuous P)
    (lim : Tendsto (fun n : ℕ => P (F^[n] x)) atTop (𝓝 c)) :
    ∀ k : ℕ, P (F^[k] x) = c :=
  observation_constant hF isCompact_univ (Frequently.of_forall fun _ => Set.mem_univ _) hP lim

/-- Proper metric spaces include finite-dimensional real normed spaces. -/
theorem bounded_orbit [ProperSpace X] (hF : Isometry F)
    (bounded : Bornology.IsBounded (Set.range (fun n : ℕ => F^[n] x))) (hP : Continuous P)
    (lim : Tendsto (fun n : ℕ => P (F^[n] x)) atTop (𝓝 c)) :
    ∀ k : ℕ, P (F^[k] x) = c :=
  observation_constant hF bounded.isCompact_closure
    (Frequently.of_forall fun n => subset_closure ⟨n, rfl⟩) hP lim

end DeepThought.ScatterReturn
