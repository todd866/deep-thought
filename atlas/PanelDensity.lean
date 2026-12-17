import Mathlib.Tactic.Choose
import Mathlib.Topology.Constructions
import Mathlib.Topology.Sequences

open Filter
open scoped Topology

namespace DeepThought.PanelDensity

/-- Prefix matching at every finite horizon places `B` inside `closure S`
in the product topology on `ℕ → X`. -/
theorem subset_closure_of_prefix_matching
    {X : Type*} [TopologicalSpace X] {S B : Set (ℕ → X)}
    (hmatch : ∀ z ∈ B, ∀ k : ℕ, ∃ w ∈ S, ∀ i < k, w i = z i) :
    B ⊆ closure S := by
  intro z hz
  choose w hw using hmatch z hz
  have htend : Tendsto w atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro i
    have heq : (fun k => w k i) =ᶠ[atTop] fun _ => z i :=
      eventually_atTop.2 ⟨i + 1, fun k hk => (hw k).2 i (Nat.lt_of_succ_le hk)⟩
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun k => (hw k).1)

/-- A trajectory is eventually zero if it vanishes from some index onward. -/
def EventuallyZero {X : Type*} [Zero X] (w : ℕ → X) : Prop :=
  ∃ N : ℕ, ∀ i, N ≤ i → w i = 0

/-- Explicit prefix truncation of a trajectory `z` at horizon `k`. -/
def truncate {X : Type*} [Zero X] (z : ℕ → X) (k : ℕ) : ℕ → X :=
  fun i => if i < k then z i else 0

theorem truncate_eq_of_lt {X : Type*} [Zero X] (z : ℕ → X) (k : ℕ) {i : ℕ} (hi : i < k) :
    truncate z k i = z i :=
  ite_eq_left hi

theorem truncate_eventuallyZero {X : Type*} [Zero X] (z : ℕ → X) (k : ℕ) :
    EventuallyZero (truncate z k) :=
  ⟨k, fun _ hi => ite_eq_right (Nat.not_lt.2 hi)⟩

theorem truncate_mem_pi {X : Type*} [Zero X] {C : ℕ → Set X}
    (h0 : ∀ i, (0 : X) ∈ C i) {z : ℕ → X} (hz : z ∈ Set.univ.pi C) (k : ℕ) :
    truncate z k ∈ Set.univ.pi C := by
  intro i _
  dsimp only [truncate]
  by_cases hi : i < k
  · rw [ite_eq_left hi]
    exact hz i (Set.mem_univ i)
  · rw [ite_eq_right hi]
    exact h0 i

/-- Eventually-zero trajectories inside a product box containing `0` in every coordinate
match every prefix of every trajectory in the box via explicit truncation. -/
theorem prefix_matching_eventuallyZero_in_productBox
    {X : Type*} [Zero X] {C : ℕ → Set X}
    (h0 : ∀ i, (0 : X) ∈ C i) :
    ∀ z ∈ Set.univ.pi C, ∀ k : ℕ,
      ∃ w ∈ {w ∈ Set.univ.pi C | EventuallyZero w}, ∀ i < k, w i = z i := by
  intro z hz k
  exact ⟨truncate z k, ⟨truncate_mem_pi h0 hz k, truncate_eventuallyZero z k⟩,
    fun _ hi => truncate_eq_of_lt z k hi⟩

theorem productBox_subset_closure_eventuallyZero
    {X : Type*} [TopologicalSpace X] [Zero X] {C : ℕ → Set X}
    (h0 : ∀ i, (0 : X) ∈ C i) :
    Set.univ.pi C ⊆ closure {w ∈ Set.univ.pi C | EventuallyZero w} :=
  subset_closure_of_prefix_matching (prefix_matching_eventuallyZero_in_productBox h0)

/-- If `S` misses a finite cylinder of open coordinate neighbourhoods,
no point in that cylinder lies in `closure S`. -/
theorem not_mem_closure_of_disjoint_cylinder
    {X : Type*} [TopologicalSpace X] {S : Set (ℕ → X)}
    {I : Set ℕ} {U : ℕ → Set X}
    (hI : I.Finite) (hU : ∀ i ∈ I, IsOpen (U i))
    (hmiss : Disjoint S (I.pi U))
    {z : ℕ → X} (hz : z ∈ I.pi U) :
    z ∉ closure S := by
  intro hcl
  have ⟨w, hw⟩ := mem_closure_iff.1 hcl (I.pi U) (isOpen_set_pi hI hU) hz
  exact Set.disjoint_left.1 hmiss hw.2 hw.1

/-- Any nonempty bank contained in a missed open finite cylinder cannot lie in `closure S`. -/
theorem not_subset_closure_of_disjoint_cylinder
    {X : Type*} [TopologicalSpace X] {S B : Set (ℕ → X)}
    {I : Set ℕ} {U : ℕ → Set X}
    (hI : I.Finite) (hU : ∀ i ∈ I, IsOpen (U i))
    (hmiss : Disjoint S (I.pi U))
    (hBne : B.Nonempty) (hBsub : B ⊆ I.pi U) :
    ¬ B ⊆ closure S := by
  intro hsub
  have ⟨z, hzB⟩ := hBne
  exact not_mem_closure_of_disjoint_cylinder hI hU hmiss (hBsub hzB) (hsub hzB)

/-- In particular, a nonempty finite open cylinder missed by `S` cannot lie in `closure S`. -/
theorem cylinder_not_subset_closure_of_disjoint
    {X : Type*} [TopologicalSpace X] {S : Set (ℕ → X)}
    {I : Set ℕ} {U : ℕ → Set X}
    (hI : I.Finite) (hU : ∀ i ∈ I, IsOpen (U i))
    (hmiss : Disjoint S (I.pi U))
    {z : ℕ → X} (hz : ∀ i ∈ I, z i ∈ U i) :
    ¬ I.pi U ⊆ closure S :=
  not_subset_closure_of_disjoint_cylinder hI hU hmiss ⟨z, hz⟩ (fun _ h => h)

/-- Likewise, a full nonempty product-box bank inside a missed open finite cylinder
cannot lie in `closure S`. -/
theorem productBox_not_subset_closure_of_disjoint_cylinder
    {X : Type*} [TopologicalSpace X] {S : Set (ℕ → X)}
    {I : Set ℕ} {U C : ℕ → Set X}
    (hI : I.Finite) (hU : ∀ i ∈ I, IsOpen (U i))
    (hmiss : Disjoint S (I.pi U))
    (hCne : ∀ i, (C i).Nonempty) (hCsub : ∀ i ∈ I, C i ⊆ U i) :
    ¬ Set.univ.pi C ⊆ closure S :=
  not_subset_closure_of_disjoint_cylinder hI hU hmiss
    ⟨fun i => Classical.choose (hCne i), fun i _ => Classical.choose_spec (hCne i)⟩
    (fun _ hw i hi => hCsub i hi (hw i (Set.mem_univ i)))

end DeepThought.PanelDensity
