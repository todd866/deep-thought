import Mathlib
import ClockScale
namespace DeepThought.ClockRisk
open MeasureTheory DeepThought.ClockCompletion DeepThought.ClockScale
open scoped ENNReal
variable {I A Ω : Type} {p : I → ℕ} {x : Bank I A}

-- All finite selections replay along a single schedule independent
-- of the random tape. The point at which replay begins can vary.
theorem factorialReplay (odd : ∀ i, p i%2=1) (hx : cycles p x)
    (k : ℕ) (L : List I) : ∃ R : ℕ, ∀ m ≥ R, sameFilm p x L k (k+m.factorial) := by
  obtain ⟨r,hr,h⟩ := replay (A:=A) odd L
  refine ⟨r,?_⟩
  intro m hm
  obtain ⟨j,e⟩ := Nat.dvd_factorial hr hm
  rw [e]; exact h x hx k j

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {accept : ℕ → Set Ω}

-- Only yes decisions at the reference grid need finite evidence.
-- No measurability of the certificate-selection function is needed.
def certified (μ : Measure Ω) (p : I → ℕ) (x : Bank I A)
    (accept : ℕ → Set Ω) (k : ℕ) :=
  ∀ᵐ ω ∂μ, ω ∈ accept k → ∃ L : List I, ∀ j, sameFilm p x L k j → ω ∈ accept j

theorem transfer (odd : ∀ i, p i%2=1) (hx : cycles p x) {k : ℕ}
    (cert : certified μ p x accept k) {c : ℝ} (hc : 0 ≤ c)
    (gap : c < μ.real (accept k)) :
    ∃ R : ℕ, ∀ m ≥ R, c < μ.real (accept (k+m.factorial)) := by
  let tail : ℕ → Set Ω := fun r => {ω | ∀ m ≥ r, ω ∈ accept (k+m.factorial)}
  have mono : Monotone tail := by
    intro r s le ω h m hm; exact h m (le.trans hm)
  have covered : μ (accept k) ≤ μ (⋃ r, tail r) := by
    apply measure_mono_ae
    filter_upwards [cert] with ω h yes
    obtain ⟨L,valid⟩ := h yes
    obtain ⟨R,repeats⟩ := factorialReplay odd hx k L
    exact Set.mem_iUnion.mpr ⟨R,fun m hm => valid _ (repeats m hm)⟩
  rw [mono.measure_iUnion] at covered
  have big : ∃ r, c < μ.real (tail r) := by
    by_contra! small
    apply gap.not_ge
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hc).mp
    exact covered.trans (iSup_le (fun r =>
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) hc).mpr (small r)))
  obtain ⟨r,h⟩ := big
  refine ⟨r,?_⟩
  intro m hm
  exact h.trans_le (measureReal_mono (fun ω hw => hw m hm))

-- At sample index one, the deadline has arrived exactly on grid zero.
-- Any advantage there turns into a disadvantage on all sufficiently
-- late members of the same deterministic subsequence of finer grids.
theorem coinBound (odd : ∀ i, p i%2=1) (hx : cycles p x)
    (cert : certified μ p x accept 0) (meas : ∀ k, MeasurableSet (accept k)) :
    μ.real (accept 0) ≤ 1/2 ∨
    ∃ R : ℕ, ∀ m ≥ R, 0 < m.factorial ∧ μ.real ((accept m.factorial)ᶜ) < 1/2 := by
  by_cases low : μ.real (accept 0) ≤ 1/2
  · exact Or.inl low
  obtain ⟨R,h⟩ := transfer odd hx cert (by norm_num) (lt_of_not_ge low)
  refine Or.inr ⟨R,?_⟩
  intro m hm
  refine ⟨Nat.factorial_pos _,?_⟩
  rw [probReal_compl_eq_one_sub (meas _)]
  have a := h m hm
  rw [Nat.zero_add] at a
  linarith

-- Coupled outputs agree with arbitrarily high probability even when the
-- output space is infinite. Only equality events need be measurable.
theorem coupled {Y : Type} (odd : ∀ i, p i%2=1) (hx : cycles p x) (k : ℕ)
    (out : ℕ → Ω → Y)
    (meas : ∀ j, MeasurableSet {ω | out j ω = out k ω})
    (locality : ∀ᵐ ω ∂μ, ∃ L : List I, ∀ j, sameFilm p x L k j → out j ω = out k ω)
    (ε : ℝ) (pos : 0 < ε) :
    ∃ R : ℕ, ∀ m ≥ R, μ.real {ω | out (k+m.factorial) ω ≠ out k ω} < ε := by
  let eqAt := fun j => {ω | out j ω = out k ω}
  have cert : certified μ p x eqAt k := by
    filter_upwards [locality] with ω h _
    exact h
  have all : eqAt k = Set.univ := by ext; simp [eqAt]
  have high : max 0 (1-ε) < μ.real (eqAt k) := by
    rw [all,probReal_univ]
    exact max_lt (by norm_num) (by linarith)
  obtain ⟨R,h⟩ := transfer odd hx cert (le_max_left _ _) high
  refine ⟨R,?_⟩
  intro m hm
  change μ.real (eqAt (k+m.factorial))ᶜ < ε
  rw [probReal_compl_eq_one_sub (meas _)]
  have a := (le_max_right _ _).trans_lt (h m hm)
  unfold eqAt at a
  linarith
end DeepThought.ClockRisk
