import ScatterSplit
import ScatterContract
import ScatterEscape
import ScatterEnvelope
import Mathlib.Topology.MetricSpace.PiNat

/-! Classify the compatible initial states using only a two-sided
analogue record and a global energy budget. There is a unique minimum.
At every strictly larger budget the entire level is contractible and
noncompact, yet it contains copies of every separable metric space. -/
namespace DeepThought.ScatterLevel
open ScatterGate ScatterLine ScatterSplit ScatterShell ScatterEscape ScatterEnvelope
noncomputable section
variable {ι : Type} [Fintype ι] [Nonempty ι]

def level (s : State ι) (E : ℝ) : Set (State ι) :=
  {t | Same t s ∧ FiniteEnergy t ∧ total t = E}

def sublevel (s : State ι) (E : ℝ) : Set (State ι) :=
  {t | Same t s ∧ FiniteEnergy t ∧ total t ≤ E}

def excess (s : State ι) (E : ℝ) : ℝ :=
  (E - minimum s) / (Fintype.card ι : ℝ)

private theorem size : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos

/-- Everything on the right is determined by the observed assembly. -/
theorem from_record {s : State ι} (hs : FiniteEnergy s) :
    minimum s = (Fintype.card ι : ℝ) * (avg s.1)^2 +
      (1/4 : ℝ) * (∑ i, ∑' k : ℤ, (trace s i k)^2) +
      (15/16 : ℝ) * (∑ i, ∑' k : ℤ, (trace s i (k+1) - trace s i k)^2) := by
  change ScatterGate.sq s.1 + stored (fun n => err (s.2.1 n)) +
    stored (fun n => err (s.2.2 n)) = _
  rw [split_sq s.1]
  linarith [total_balance hs]

theorem put_embedding (s : State ι) : Topology.IsClosedEmbedding (put s) :=
  Function.LeftInverse.isClosedEmbedding (readback s) continuous_extract (continuous_put s)

private theorem ratio {s : State ι} (E : ℝ) (r : ℝ) :
    r = excess s E ↔ minimum s + (Fintype.card ι : ℝ)*r = E := by
  rw [excess, eq_div_iff (size (ι := ι)).ne']
  constructor <;> intro h <;> linarith

private theorem ratio_le {s : State ι} (E : ℝ) (r : ℝ) :
    r ≤ excess s E ↔ minimum s + (Fintype.card ι : ℝ)*r ≤ E := by
  rw [excess, le_div_iff₀ (size (ι := ι))]
  constructor <;> intro h <;> linarith

theorem level_eq {s : State ι} (hs : FiniteEnergy s) (E : ℝ) :
    level s E = put s '' shell (excess s E) := by
  ext t
  constructor
  · rintro ⟨h, ht, e⟩
    refine ⟨extract t, ⟨means_finite ht.1, means_finite ht.2, (ratio E _).mpr ?_⟩, recover h⟩
    rwa [decomposition ht, minimum_same h] at e
  · rintro ⟨p, ⟨ha, hb, hp⟩, rfl⟩
    obtain ⟨hf, he⟩ := balance hs (p := p) ha hb
    exact ⟨ScatterSplit.visible _ _, hf, he.trans ((ratio E _).mp hp)⟩

theorem sublevel_eq {s : State ι} (hs : FiniteEnergy s) (E : ℝ) :
    sublevel s E = put s '' ball (excess s E) := by
  ext t
  constructor
  · rintro ⟨h, ht, e⟩
    refine ⟨extract t, ⟨means_finite ht.1, means_finite ht.2, (ratio_le E _).mpr ?_⟩, recover h⟩
    rwa [decomposition ht, minimum_same h] at e
  · rintro ⟨p, ⟨ha, hb, hp⟩, rfl⟩
    obtain ⟨hf, he⟩ := balance hs (p := p) ha hb
    exact ⟨ScatterSplit.visible _ _, hf, he.le.trans ((ratio_le E _).mp hp)⟩

def classify {s : State ι} (hs : FiniteEnergy s) (E : ℝ) :
    ↥(shell (excess s E)) ≃ₜ ↥(level s E) :=
  ((put_embedding s).isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr (level_eq hs E).symm)

theorem possible {s : State ι} (hs : FiniteEnergy s) (E : ℝ) :
    (level s E).Nonempty ↔ minimum s ≤ E := by
  rw [level_eq hs, Set.image_nonempty, nonempty_iff, ratio_le, mul_zero, add_zero]

theorem unique {s : State ι} (hs : FiniteEnergy s) :
    level s (minimum s) = {base s} := by
  rw [level_eq hs, excess, sub_self, zero_div, ScatterShell.zero, Set.image_singleton, put_zero]

theorem contractible {s : State ι} (hs : FiniteEnergy s) {E : ℝ} (he : minimum s ≤ E) :
    ContractibleSpace ↥(level s E) :=
  (classify hs E).contractibleSpace_iff.mp
    (ScatterContract.contractible (div_nonneg (sub_nonneg.mpr he) size.le))

theorem noncompact {s : State ι} (hs : FiniteEnergy s) {E : ℝ} (he : minimum s < E) :
    ¬ IsCompact (level s E) := by
  intro h
  have e : 0 < excess s E := div_pos (sub_pos.mpr he) size
  have := isCompact_iff_compactSpace.mp h
  exact ScatterEscape.noncompact e
    (isCompact_iff_compactSpace.mpr (classify hs E).symm.compactSpace)

theorem universal {s : State ι} (hs : FiniteEnergy s) {E : ℝ} (he : minimum s < E)
    (X : Type*) [MetricSpace X] [TopologicalSpace.SeparableSpace X] :
    ∃ f : X → ↥(level s E), Topology.IsEmbedding f := by
  obtain ⟨g, hg⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  have e : 0 < excess s E := div_pos (sub_pos.mpr he) size
  exact ⟨_, (classify hs E).isEmbedding.comp ((ScatterShell.embedding e).isEmbedding.comp hg)⟩

theorem local_closure {s : State ι} (hs : FiniteEnergy s) (E : ℝ) :
    closure (level s E) = sublevel s E := by
  rw [level_eq hs, sublevel_eq hs,
    (put_embedding s).isClosedMap.closure_image_eq_of_continuous (continuous_put s),
    shell_closure]

theorem compact_sublevel {s : State ι} (hs : FiniteEnergy s) (E : ℝ) :
    IsCompact (sublevel s E) := by
  rw [sublevel_eq hs]
  exact (compact_ball _).image (continuous_put s)

end
end DeepThought.ScatterLevel
