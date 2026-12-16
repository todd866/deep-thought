import ScatterTripleBudget
import ScatterLoops

/-! A precise window in the common absolute tolerance for two noisy
scans. Within it, the direction of the two means has a continuous
section. Below it that direction misses the vertical axis. Above it
the same section contracts through a state with no direction. -/
namespace DeepThought.ScatterBand
open ScatterLine ScatterCube ScatterScans ScatterTriple ScatterTripleBudget
open ScatterSplit ScatterPhase
open ScatterTolerance (barrier)
noncomputable section

variable {p : Cube} {k : ℕ} {δ : ℝ}

def state (p : Cube) (k : ℕ) (r : ℝ) (z : Circle) := put (seed p) (triple p k r z)

theorem at_mode (p : Cube) (k : ℕ) (r : ℝ) (z : Circle) :
    signal (k+2) (state p k r z) = (√(r/2) : ℂ) * (z : ℂ) := by
  rw [signal, state, readback, middle_mode]

theorem continuous_state (p : Cube) (k : ℕ) :
    Continuous (fun x : ℝ × Circle => state p k x.1 x.2) :=
  (continuous_put (seed p)).comp (continuous_triple p k)

theorem below (h : δ < low p k) (s : ↥(both p δ δ)) :
    (signal (k+2) s.val).re ≠ 0 := by
  rw [signal, ScatterPairs.mode_re]
  intro e
  have a := forced s.property (k+2)
  rw [e] at a
  unfold low at h
  linarith

def turn (h : low p k ≤ δ) : C(Circle, ↥(both p δ δ)) :=
  ⟨fun z => ⟨state p k (turnLoad p k) z, fits ⟨(turn_pos p k).le, le_rfl⟩
    ((diff p k).le.trans h) h z⟩,
    ((continuous_state p k).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

def phase (h : δ < high p k) : C(↥(both p δ δ), Circle) :=
  let proj : C(↥(both p δ δ), ↥(room p Set.univ (fun _ => δ))) :=
    ⟨fun s => ⟨s.val, s.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  (read (p := p) (ε := fun _ => δ) (Set.mem_univ (k+2)) h).comp proj

theorem recover (lo : low p k ≤ δ) (hi : δ < high p k) :
    Function.LeftInverse (phase hi) (turn lo) := by
  intro z
  apply Circle.ext
  let a := signal (k+2) (state p k (turnLoad p k) z)
  change a / (‖a‖ : ℂ) = (z : ℂ)
  have hp : 0 < √(turnLoad p k / 2) := Real.sqrt_pos.mpr (half_pos (turn_pos _ _))
  unfold a
  rw [at_mode, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]

theorem centre_mem (h : high p k ≤ δ) (z : Circle) : state p k 0 z ∈ both p δ δ := by
  have lo : low p k ≤ δ := by linarith [diff p k, turn_pos p k]
  exact fits ⟨le_rfl, (turn_pos p k).le⟩ (by simpa using h) lo z

/-- The coordinate is nonzero everywhere and all its directions can be
chosen continuously. This is a property of a specified pair of means. -/
def FullPhase (p : Cube) (k : ℕ) (δ : ℝ) : Prop :=
  (∀ s ∈ both p δ δ, signal (k+2) s ≠ 0) ∧
    ∃ f : C(Circle, ↥(both p δ δ)), ∀ z : Circle, ∃ r : ℝ, 0 < r ∧
      signal (k+2) (f z).val = (r : ℂ) * (z : ℂ)

theorem sharp (p : Cube) (k : ℕ) (δ : ℝ) :
    FullPhase p k δ ↔ low p k ≤ δ ∧ δ < high p k := by
  constructor
  · rintro ⟨safe, f, hf⟩
    constructor
    · by_contra! lt
      let z : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
      obtain ⟨r, _, e⟩ := hf z
      apply below lt (f z)
      rw [e]
      simp [z]
    · by_contra! ge
      apply safe _ (centre_mem ge 1)
      rw [at_mode]
      simp
  · rintro ⟨lo, hi⟩
    refine ⟨fun s hs => ?_, turn lo, fun z => ⟨_, Real.sqrt_pos.mpr (half_pos (turn_pos p k)),
      at_mode p k (turnLoad p k) z⟩⟩
    exact protected_mode (p := p) (ε := fun _ => δ) (Set.mem_univ (k+2)) hi ⟨s, hs.1⟩

end
end DeepThought.ScatterBand
