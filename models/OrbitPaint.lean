import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! A continuous separator with exact zero and one sets, including empty sets. -/
namespace DeepThought.OrbitPaint
noncomputable section
variable {X : Type*} [PseudoMetricSpace X] {A B : Set X}

open Classical in
def dset (s : Set X) (x : X) : ℝ :=
  if s.Nonempty then Metric.infDist x s else 1

theorem continuous_dset (s : Set X) : Continuous (dset s) := by
  unfold dset
  split
  · exact Metric.continuous_infDist_pt (s := s)
  · exact continuous_const

theorem dset_nonneg (s : Set X) (x : X) : 0 ≤ dset s x := by
  unfold dset
  split
  · exact Metric.infDist_nonneg
  · exact zero_le_one

theorem dset_zero_iff {s : Set X} (hs : IsClosed s) (x : X) : dset s x = 0 ↔ x ∈ s := by
  unfold dset
  split
  · rename_i h
    exact (hs.mem_iff_infDist_zero h).symm
  · rename_i h
    exact iff_of_false one_ne_zero (fun hx => h ⟨x,hx⟩)

theorem positive (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) (x : X) :
    0 < dset A x + dset B x := by
  have a := dset_nonneg A x
  have b := dset_nonneg B x
  by_contra! h
  exact Set.disjoint_left.mp hd ((dset_zero_iff ha x).mp (by linarith))
    ((dset_zero_iff hb x).mp (by linarith))

theorem paint_spec (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) :
    ∃ p : C(X, ℝ), (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧
      (∀ x, p x = 1 ↔ x ∈ A) ∧ (∀ x, p x = 0 ↔ x ∈ B) := by
  have pos := positive ha hb hd
  refine ⟨⟨fun x => dset B x / (dset A x + dset B x),
    (continuous_dset B).div ((continuous_dset A).add (continuous_dset B))
      (fun x => (pos x).ne')⟩,?_,?_,?_⟩
  · intro x
    exact ⟨div_nonneg (dset_nonneg B x) (pos x).le,
      (div_le_one₀ (pos x)).mpr (le_add_of_nonneg_left (dset_nonneg A x))⟩
  · intro x
    change dset B x / (dset A x + dset B x) = 1 ↔ x ∈ A
    rw [div_eq_one_iff_eq (pos x).ne',← dset_zero_iff ha x]
    constructor <;> intro e <;> linarith
  · intro x
    change dset B x / (dset A x + dset B x) = 0 ↔ x ∈ B
    rw [div_eq_zero_iff,or_iff_left (pos x).ne',dset_zero_iff hb]

end
end DeepThought.OrbitPaint
