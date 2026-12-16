import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Reachability under local errors. In a connected space a proper
open thickening contains an entire new half-radius ball, disjoint
from the unperturbed image. No regularity of the update is needed. -/
namespace DeepThought.MarkExpansion
open MeasureTheory Metric Set
noncomputable section

variable {X : Type*} [MetricSpace X]

def post (f : X → X) (r : ℝ) (s : Set X) := {y | ∃ x ∈ s, dist y (f x) < r}

theorem post_open (f : X → X) (r : ℝ) (s : Set X) : IsOpen (post f r s) := by
  have eq : post f r s = ⋃ x ∈ s, ball (f x) r := by ext; simp [post]
  rw [eq]
  exact isOpen_biUnion (fun _ _ => isOpen_ball)

theorem image_mem {r : ℝ} (hr : 0 < r) (f : X → X) {s : Set X} :
    f '' s ⊆ post f r s := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,hx,by simpa⟩

theorem fresh [PreconnectedSpace X] {r : ℝ} (hr : 0 < r) (f : X → X)
    {s : Set X} (hs : s.Nonempty) (proper : post f r s ≠ univ) :
    ∃ z, ball z (r/2) ⊆ post f r s ∧ Disjoint (ball z (r/2)) (f '' s) := by
  let a := f '' s
  have ne : a.Nonempty := hs.image f
  have thick (y : X) : y ∈ post f r s ↔ infDist y a < r := by
    rw [infDist_lt_iff ne]
    exact ⟨fun ⟨x,hx,h⟩ => ⟨f x,⟨x,hx,rfl⟩,h⟩,
      fun ⟨_,⟨x,hx,e⟩,h⟩ => ⟨x,hx,by rwa [e]⟩⟩
  obtain ⟨u,hu⟩ := ne
  obtain ⟨v,hv⟩ := Set.nonempty_compl.mpr proper
  have far : r ≤ infDist v a := not_lt.mp (fun h => hv ((thick v).mpr h))
  have hit : r/2 ∈ Set.range (fun x => infDist x a) :=
    intermediate_value_univ u v (continuous_infDist_pt a)
      ⟨by rw [infDist_zero_of_mem hu]; linarith,by linarith⟩
  obtain ⟨z,hz⟩ := hit
  change infDist z a = r/2 at hz
  refine ⟨z,fun x hx => (thick x).mpr ?_,by rw [← hz]; exact disjoint_ball_infDist⟩
  have h : infDist x a ≤ infDist z a + dist x z := infDist_le_infDist_add_dist
  linarith [mem_ball.mp hx]

variable [MeasurableSpace X]

/-- An upper bound on the excess mass sent into any measurable target. -/
def Defect (μ ν : Measure X) (f : X → X) (d : ℝ) : Prop :=
  ∀ s : Set X, MeasurableSet s → μ.real (f ⁻¹' s) ≤ ν.real s + d

omit [MetricSpace X] in
theorem transported {μ ν : Measure X} {f : X → X} (hf : MeasurePreserving f μ ν) :
    Defect μ ν f 0 := fun _ h => by rw [hf.measureReal_preimage h.nullMeasurableSet, add_zero]

omit [MetricSpace X] in
theorem gain {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → X} {d : ℝ} (h : Defect μ ν f d) {s t b : Set X}
    (ht : MeasurableSet t) (hb : MeasurableSet b) (inside : b ⊆ t)
    (spare : Disjoint b (f '' s)) (inc : f '' s ⊆ t) :
    μ.real s + ν.real b ≤ ν.real t + d := by
  have sub : s ⊆ f ⁻¹' (t \ b) :=
    fun x hx => ⟨inc ⟨x,hx,rfl⟩, fun e => disjoint_left.mp spare e ⟨x,hx,rfl⟩⟩
  have main := (measureReal_mono sub (μ := μ)).trans (h _ (ht.diff hb))
  have e : ν.real t = ν.real (t \ b) + ν.real b := by
    rw [← measureReal_union disjoint_sdiff_left hb, sdiff_union_of_subset inside]
  linarith

/-- Compactness turns full support into a uniform ball-mass bound. -/
theorem uniform_ball [CompactSpace X] [Nonempty X] (μ : Measure X)
    [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ] {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : X, c ≤ μ.real (ball z r) := by
  obtain ⟨t,h⟩ := isCompact_univ.elim_finite_subcover (fun x : X => ball x (r/2))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos hr)⟩)
  have cover (z : X) : ∃ y ∈ t, dist z y < r/2 := by
    simpa using h (mem_univ z)
  obtain ⟨u⟩ := ‹Nonempty X›
  obtain ⟨b,hb,_⟩ := cover u
  obtain ⟨a,_,ha⟩ := t.exists_min_image (fun x => μ.real (ball x (r/2))) ⟨b,hb⟩
  refine ⟨_,ENNReal.toReal_pos (measure_ball_pos μ a (half_pos hr)).ne' (measure_ne_top _ _),?_⟩
  intro z
  obtain ⟨y,hy,hz⟩ := cover z
  apply (ha y hy).trans
  refine measureReal_mono (fun x hx => mem_ball.mpr ?_)
  linarith [dist_triangle x y z, dist_comm y z, mem_ball.mp hx]

end
end DeepThought.MarkExpansion
