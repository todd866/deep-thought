import MarkReach

/-! Charge a global distortion allowance once per tick, even with
many messages. Each still-readable message needs a separate fresh
ball. An arbitrary decoder only sees the last state. -/
namespace DeepThought.MarkCapacity
open MarkExpansion MarkReach MeasureTheory Metric Set
open scoped Function
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [PreconnectedSpace X] {ι : Type*} [Fintype ι]

theorem growth {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → X} {d c r : ℝ} (law : Defect μ ν f d) (hr : 0 < r)
    (mass : ∀ z, c ≤ ν.real (ball z (r/2))) {s : ι → Set X}
    (hs : ∀ i, (s i).Nonempty) (ht : ∀ i, post f r (s i) ≠ univ)
    (sep : Pairwise (fun i j => Disjoint (post f r (s i)) (post f r (s j)))) :
    μ.real (⋃ i, s i) + Fintype.card ι * c ≤ ν.real (⋃ i, post f r (s i)) + d := by
  choose z sub spare using fun i => fresh hr f (hs i) (ht i)
  let b := fun i => ball (z i) (r/2)
  have openB (i : ι) : MeasurableSet (b i) := isOpen_ball.measurableSet
  have pair : Pairwise (Disjoint on b) := fun i j h => (sep h).mono (sub i) (sub j)
  have count : Fintype.card ι * c ≤ ν.real (⋃ i, b i) := by
    rw [measureReal_iUnion_fintype pair openB]
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => show c ≤ ν.real (b i) from mass (z i)))
  have free : Disjoint (⋃ i, b i) (f '' (⋃ i, s i)) := by
    apply disjoint_left.mpr
    rintro _ hu ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    by_cases h : i = j
    · subst j
      exact disjoint_left.mp (spare i) hi ⟨x,hj,rfl⟩
    · exact disjoint_left.mp (sep h) (sub i hi) (image_mem hr f ⟨x,hj,rfl⟩)
  have inc : f '' (⋃ i, s i) ⊆ ⋃ i, post f r (s i) := by
    rw [image_iUnion]
    exact iUnion_mono (fun _ => image_mem hr f)
  exact (add_le_add_right count _).trans (gain law
    (isOpen_iUnion (fun _ => post_open _ _ _)).measurableSet (MeasurableSet.iUnion openB)
    (iUnion_mono sub) free inc)

variable [Nontrivial ι] {F : ℕ → X → X} {r c d : ℕ → ℝ} {code : ι → X} {N : ℕ}

/-- The reference law can change with the step. For exact transport,
choose d identically zero using MarkExpansion.transported. -/
theorem capacity (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    (law : ∀ n, Defect (μ n) (μ (n+1)) (F n) (d n)) (hr : ∀ n, 0 < r n)
    (mass : ∀ n z, c n ≤ (μ (n+1)).real (ball z (r n / 2)))
    (read : Readable F r code N) :
    Fintype.card ι * ∑ n ∈ Finset.range N, c n ≤ 1 + ∑ n ∈ Finset.range N, d n := by
  let u := fun n => ⋃ i, reach F r (code i) n
  have bound (k : ℕ) (hk : k ≤ N) :
      Fintype.card ι * ∑ i ∈ Finset.range k, c i ≤
        (μ k).real (u k) + ∑ i ∈ Finset.range k, d i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step : (μ k).real (u k) + Fintype.card ι * c k ≤ (μ (k+1)).real (u (k+1)) + d k :=
        growth (s := fun i => reach F r (code i) k) (law k) (hr k) (mass k)
          (fun i => live hr (code i) k) (proper hr read hk) (fun _ _ h => separated hr read hk h)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      linarith [ih (by omega)]
  have top : (μ N).real (u N) ≤ 1 := by
    simp
  exact (bound N le_rfl).trans (add_le_add_left top _)

theorem stationary {μ : Measure X} [IsProbabilityMeasure μ]
    (law : ∀ n, MeasurePreserving (F n) μ μ) {e b : ℝ} (he : 0 < e)
    (mass : ∀ z, b ≤ μ.real (ball z (e / 2)))
    (read : Readable F (fun _ => e) code N) :
    (Fintype.card ι : ℝ) * (N * b) ≤ 1 := by
  simpa using capacity (c := fun _ => b) (d := fun _ => 0) (fun _ => μ)
    (fun i => transported (law i)) (fun _ => he) (fun _ => mass) read

end
end DeepThought.MarkCapacity
