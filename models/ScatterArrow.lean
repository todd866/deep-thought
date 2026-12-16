import ScatterConsensus

/-! The two halves of the line exchange roles under time reversal. On
finite-energy states the local limits in either direction coincide. This
restricts readings that are nondecreasing on the entire finite-energy
domain and continuous at equilibrium in the product topology. -/
namespace DeepThought.ScatterArrow
open Function Filter Topology ScatterGate ScatterLine ScatterConsensus
noncomputable section

variable {ι : Type}

def reverse (s : State ι) : State ι := (s.1, s.2.2, s.2.1)

theorem reverse_twice (s : State ι) : reverse (reverse s) = s := rfl

theorem continuous_reverse : Continuous (reverse (ι := ι)) := by
  unfold reverse
  fun_prop

variable [Fintype ι]

theorem conjugate (s : State ι) : reverse (step (reverse s)) = undo s := rfl

theorem backward (s : State ι) (n : ℕ) :
    undo^[n] s = reverse (step^[n] (reverse s)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, ← conjugate, reverse_twice]

theorem reverse_finite (s : State ι) : FiniteEnergy (reverse s) ↔ FiniteEnergy s :=
  and_comm

theorem undo_finite {s : State ι} (hs : FiniteEnergy s) : FiniteEnergy (undo s) := by
  rw [← conjugate, reverse_finite]
  exact stays_finite ((reverse_finite s).mpr hs)

variable [Nonempty ι]

/-- Backward convergence needs only the original output half to have
finite squared amplitude, just as forward convergence uses only the input. -/
theorem backward_limit {s : State ι} (h : finiteLine s.2.2) :
    Tendsto (fun n => undo^[n] s) atTop (𝓝 (settled ι (avg s.1))) := by
  simp only [backward]
  exact (continuous_reverse.tendsto _).comp (local_limit (s := reverse s) h)

theorem both_limits {s : State ι} (hs : FiniteEnergy s) :
    Tendsto (fun n => step^[n] s) atTop (𝓝 (settled ι (avg s.1))) ∧
    Tendsto (fun n => undo^[n] s) atTop (𝓝 (settled ι (avg s.1))) :=
  ⟨local_limit hs.1, backward_limit hs.2⟩

/-- The present reading lies between the two limiting readings. It
suffices to assume continuity at this orbit's single limiting state. -/
theorem factor (read : State ι → ℝ) {s : State ι}
    (hc : ContinuousAt read (settled ι (avg s.1)))
    (mono : ∀ x, FiniteEnergy x → read x ≤ read (step x)) (hs : FiniteEnergy s) :
    read s = read (settled ι (avg s.1)) := by
  have future (n : ℕ) : read s ≤ read (step^[n] s) := by
    clear hc
    induction n generalizing s with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply]
      exact (mono s hs).trans (ih (stays_finite hs))
  have past (n : ℕ) : read (undo^[n] s) ≤ read s := by
    clear hc future
    induction n generalizing s with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply]
      have e : step (undo s) = s := (whole (ι := ι)).apply_symm_apply s
      have h := mono (undo s) (undo_finite hs)
      rw [e] at h
      exact (ih (undo_finite hs)).trans h
  exact le_antisymm (ge_of_tendsto' (hc.tendsto.comp (local_limit hs.1)) future)
    (le_of_tendsto' (hc.tendsto.comp (backward_limit hs.2)) past)

/-- There can be no strict increase at even one finite-energy state. -/
theorem no_strict_step (read : State ι → ℝ) {s : State ι}
    (hc : ContinuousAt read (settled ι (avg s.1)))
    (mono : ∀ x, FiniteEnergy x → read x ≤ read (step x)) (hs : FiniteEnergy s) :
    read (step s) = read s := by
  have hm : avg (step s).1 = avg s.1 := avg_visible _ _
  have hc' : ContinuousAt read (settled ι (avg (step s).1)) := by rwa [hm]
  rw [factor read hc' mono (stays_finite hs), hm, ← factor read hc mono hs]

/-- For a reading continuous at each equilibrium, the nondecreasing
readings are precisely the functions of the conserved assembly mean. -/
theorem monotone_iff (read : State ι → ℝ) (hc : ∀ m, ContinuousAt read (settled ι m)) :
    (∀ s, FiniteEnergy s → read s ≤ read (step s)) ↔
      ∃ f : ℝ → ℝ, ∀ s, FiniteEnergy s → read s = f (avg s.1) := by
  constructor
  · intro mono
    exact ⟨fun m => read (settled ι m), fun s hs => factor read (hc _) mono hs⟩
  · rintro ⟨f, hf⟩ s hs
    rw [hf s hs, hf (step s) (stays_finite hs), show avg (step s).1 = avg s.1 from avg_visible _ _]

end
end DeepThought.ScatterArrow
