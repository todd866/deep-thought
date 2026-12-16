import PhaseMargin
import PhaseBlind
import PhaseSamples

/-! What a full or sampled turn recovers, and a behaviour it misses.
The finite experiment needs independently warranted variation bounds. -/
namespace DeepThought.PhaseComplete
open PhaseLift PhaseScan PhaseClass PhaseMargin PhaseSamples Real
noncomputable section

theorem quiet_tail (f : Sensor) (i : ℕ) (h : ∀ z, probe f i z ≠ -f 1) :
    degree f i = 0 := by
  let c := ContinuousMap.const Torus (f 1)
  have hom : (probe c i).Homotopic (probe f i) := avoid h
  have base : (ContinuousMap.const Torus (1:Circle)).Homotopic c :=
    (logarithm _ _).mpr ⟨ContinuousMap.const _ (f 1 : ℂ).arg,
      fun _ => by simp [c, Circle.exp_arg]⟩
  rw [← local_degree hom,← congrFun ((classify _ _).mp base) i,still]

/-- Sample a *continuous lift* in turns, including both endpoints.
The reader only knows these samples modulo one with error. -/
def trace (f : Sensor) (i : ℕ) (s : Trace) : Trace :=
  fun j => up f (axis i (s j)) / (2*π)

def Within (f : Sensor) (N q : ℕ) (s : Trace) (B : ℝ) :=
  (∀ i ≥ N, ∀ z, probe f i z ≠ -f 1) ∧
  ∀ i < N, ∀ j < q, |trace f i s (j+1) - trace f i s j| ≤ B

theorem path {f : Sensor} {i N q : ℕ} {s : Trace} {B : ℝ}
    (a : s 0 = 0) (b : s q = 2*π) (h : Within f N q s B) (hi : i < N) :
    Track q B (trace f i s) (degree f i) := by
  refine ⟨h.2 i hi,?_⟩
  have z : axis i 0 = 0 := by ext j; simp [axis]
  unfold trace
  rw [a,b,z,← sub_div,increment,mul_div_cancel_right₀ _ (by positivity)]

theorem certificate {f g : Sensor} {N q : ℕ} {s : Trace} {B δ : ℝ}
    (a : s 0 = 0) (b : s q = 2*π) (hB : 0 ≤ B)
    (bound : q*B < 1 ∨ B + 2*δ < 1/2)
    (hf : Within f N q s B) (hg : Within g N q s B)
    (data : ∀ i < N, ∃ r, Fits q δ (trace f i s) r ∧ Fits q δ (trace g i s) r) :
    f.Homotopic g := by
  apply (classify _ _).mpr
  funext i
  rcases lt_or_ge i N with h|h
  · obtain ⟨r,e,d⟩ := data i h
    exact safe hB bound _ _ r _ _ (path a b hf h) (path a b hg h) e d
  · rw [quiet_tail f i (hf.1 i h),quiet_tail g i (hg.1 i h)]

/-- Even the whole continuous one-axis experiment can miss a joint
interaction that reverses the instrument on another input. -/
theorem missed :
    ∃ f : Sensor, (∀ t, f (scan t) = 1) ∧ (∃ z, f z = -1) ∧
      f.Homotopic (ContinuousMap.const Torus 1) := by
  let S : Finset ℕ := {0,1}
  refine ⟨PhaseBlind.readout S,fun t => ?_,
    ⟨_,PhaseBlind.readout_all_minus⟩,PhaseBlind.homotopic_one S⟩
  rcases le_total t (tick 1) with h|h
  · exact PhaseBlind.readout_eq_one_of_mem (i := 1) (by simp [S]) (quiet (.inl h))
  · exact PhaseBlind.readout_eq_one_of_mem (i := 0) (by simp [S]) (quiet (.inr h))

end
end DeepThought.PhaseComplete
