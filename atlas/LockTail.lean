import Mathlib
namespace DeepThought.LockTail
open MeasureTheory Finset
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (F : X → X) (G : Set X)

def run : ℕ → Set X
  | 0 => G
  | n+1 => G ∩ F ⁻¹' (run n)

def entry (n : ℕ) := (F ⁻¹' run F G n) \ G

variable (pres : MeasurePreserving F μ μ) (mg : MeasurableSet G)
include pres mg

omit [IsProbabilityMeasure μ] in
theorem measurableRun (n : ℕ) : MeasurableSet (run F G n) := by
  induction n with
  | zero => exact mg
  | succ n ih => exact mg.inter (pres.measurable ih)

theorem splitMass (n : ℕ) :
    μ.real (entry F G n) + μ.real (run F G (n+1)) = μ.real (run F G n) := by
  have m := measurableRun F G pres mg n
  have u : entry F G n ∪ run F G (n+1) = F ⁻¹' run F G n := by
    rw [run, entry]
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have d : Disjoint (entry F G n) (run F G (n+1)) := by
    rw [run]
    exact Set.disjoint_left.mpr fun _ h j => h.2 j.1
  rw [← measureReal_union d (measurableRun F G pres mg (n+1)), u]
  simp [measureReal_def, pres.measure_preimage m.nullMeasurableSet]

theorem ledger (N : ℕ) :
    (∑ n ∈ range N, μ.real (entry F G n)) + μ.real (run F G N) = μ.real G := by
  induction N with
  | zero => simp [run]
  | succ N ih => rw [sum_range_succ, add_assoc, splitMass F G pres mg, ih]

theorem permanentZero :
    μ.real (⋂ n, entry F G n) = 0 := by
  by_contra h
  have hp : 0 < μ.real (⋂ n, entry F G n) := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  obtain ⟨N,hN⟩ := exists_nat_gt (μ.real G / μ.real (⋂ n, entry F G n))
  have z := (div_lt_iff₀ hp).mp hN
  have b : (N:ℝ) * μ.real (⋂ n, entry F G n) ≤ ∑ n ∈ range N, μ.real (entry F G n) := by
    simpa using (sum_le_sum (s := range N) fun n _ =>
      measureReal_mono (μ := μ) (Set.iInter_subset (entry F G) n))
  have r : 0 ≤ μ.real (run F G N) := measureReal_nonneg
  linarith [ledger F G pres mg N]

omit pres mg in
theorem exampleSplit (n : ℕ) :
    1 / (((n:ℝ)+2)*(n+3)) + 1/(n+3) = 1/(n+2) := by
  field_simp
  <;> ring
end
end DeepThought.LockTail
