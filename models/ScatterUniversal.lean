import ScatterCube
import Mathlib.Topology.MetricSpace.PiNat

/-! How much topology can one sign history hide? Using Mathlib's
embedding of separable metric spaces in the Hilbert cube, the answer
includes every such space. This is a statement about subspaces of one
observation fibre. The fibre itself has a fixed topology. -/
namespace DeepThought.ScatterUniversal
open ScatterGate ScatterLine ScatterCube
noncomputable section

def analogue (s : State Bool) (n : ℕ) : ℝ := (step^[n] s).1 true

/-- All magnitudes stay away from the threshold. Both coordinates
are observed. The first two ticks have one negative coordinate. -/
def Fits (s : State Bool) : Prop :=
  FiniteEnergy s ∧ total s = 178/3 ∧
  (∀ n, ScatterGate.sq (s.2.1 n) = (1/4 : ℝ)^n) ∧
  ∀ n, 1 ≤ (step^[n] s).1 false ∧
    (if n < 2 then analogue s n ≤ -1/5 else 1/5 ≤ analogue s n)

theorem fits (p : Cube) : Fits (seed p) :=
  ⟨(budget p).1, (budget p).2, cell p, record p⟩

/-- One gate, one numerical budget and one sign history work for every
separable metric space. Both the hidden initial states and the analogue
future of one coordinate contain homeomorphic copies of the space. -/
theorem universal (X : Type*) [MetricSpace X] [TopologicalSpace.SeparableSpace X] :
    ∃ f : X → State Bool, Topology.IsEmbedding f ∧
      Topology.IsEmbedding (analogue ∘ f) ∧ (∀ x, Fits (f x)) ∧
      ∀ x y n, (undo^[n] (f x)).1 = (undo^[n] (f y)).1 := by
  obtain ⟨g, hg⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  exact ⟨seed ∘ g, embedding.isEmbedding.comp hg, trace_embedding.isEmbedding.comp hg,
    fun x => fits (g x), fun x y n => (past (g x) (g y) n).1⟩

theorem closed_copy (X : Type*) [MetricSpace X] [CompactSpace X] :
    ∃ f : X → State Bool, Topology.IsClosedEmbedding f ∧
      Topology.IsClosedEmbedding (analogue ∘ f) ∧ (∀ x, Fits (f x)) ∧
      ∀ x y n, (undo^[n] (f x)).1 = (undo^[n] (f y)).1 := by
  obtain ⟨f, hf, ht, he⟩ := universal X
  exact ⟨f, hf.continuous.isClosedEmbedding hf.injective,
    ht.continuous.isClosedEmbedding ht.injective, he⟩

/-- Extra time exposes exactly one more independent dial per exact reading. -/
theorem prefix_iff (p q : Cube) (N : ℕ) :
    (∀ n ≤ N, trace p n = trace q n) ↔ (∀ n < N, p n = q n) := by
  constructor
  · intro e n hn
    apply ScatterArc.injective
    have h := update p n
    rw [e _ hn, e _ hn.le] at h
    have eq : (1/2 : ℝ)^n * err (ScatterArc.arc (p n)) true =
        (1/2 : ℝ)^n * err (ScatterArc.arc (q n)) true := by
      linarith [update q n]
    exact mul_left_cancel₀ (by positivity : (1/2 : ℝ)^n ≠ 0) eq
  · intro e n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := update p n
      rw [e n hn, ih (by omega)] at h
      linarith [update q n]

end
end DeepThought.ScatterUniversal
