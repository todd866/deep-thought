import MarkWrite
import MarkCapacity
import Mathlib.Dynamics.Ergodic.Conservative

/-! Full-support conservative dynamics supplies arbitrarily precise
return chains at every starting point. A uniform mixing bound also
works with a different probability-preserving update at every tick. -/
namespace DeepThought.MarkConservative
open MeasureTheory Metric Set MarkExpansion MarkReach MarkRecurrence
noncomputable section

variable {X : Type*} [MetricSpace X] {f : X → X}

/-- Leave the initial point by a small error and follow the new orbit. -/
theorem follow {x y : X} {e : ℝ} (he : 0 < e) (h : dist (f y) (f x) < e) (n : ℕ) :
    f^[n+1] y ∈ visit f e x (n+1) := by
  induction n with
  | zero => exact ⟨x,rfl,h⟩
  | succ n ih =>
    refine ⟨_,ih,?_⟩
    change dist (f^[n+1+1] y) (f (f^[n+1] y)) < e
    simpa [Function.iterate_succ_apply']

variable [MeasurableSpace X] [OpensMeasurableSpace X]

theorem recurrent {μ : Measure X} [Measure.IsOpenPosMeasure μ]
    (hf : Continuous f) (law : Conservative f μ) : Recurrent f := by
  intro x e he
  let s := ball x e ∩ f ⁻¹' ball (f x) e
  have ho : IsOpen s := isOpen_ball.inter (isOpen_ball.preimage hf)
  have hx : x ∈ s := ⟨mem_ball_self he,mem_ball_self he⟩
  obtain ⟨m,hm,hit⟩ := law.exists_gt_measure_inter_ne_zero
    ho.measurableSet.nullMeasurableSet (ho.measure_pos μ ⟨x,hx⟩).ne' 1
  obtain ⟨y,hy,back⟩ := nonempty_of_measure_ne_zero hit
  obtain ⟨n,rfl⟩ : ∃ n, m = n+1+1 := ⟨m-2,by omega⟩
  have last : dist (f^[n+1+1] y) x < e := back.1
  rw [Function.iterate_succ_apply', dist_comm] at last
  exact ⟨_,Nat.succ_pos _,_,follow (f := f) (y := y) (x := x) he hy.2 n,last⟩

theorem cannot_write {μ : Measure X} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    (g : X ≃ₜ X) (law : MeasurePreserving g μ μ) {r : ℝ} (hr : 0 < r)
    {ι : Type*} [Nontrivial ι] (m : X) (write : ι → X) (paths : ∀ i, Path m (write i)) :
    ¬ MarkWrite.Durable g.toEquiv r write :=
  MarkWrite.common_blank (recurrent g.continuous law.conservative) hr m write paths

variable [PreconnectedSpace X]

/-- A single possible starting memory. This gives total accessibility,
a stronger conclusion than failure of decoding a specified pair. -/
theorem accessible {F : ℕ → X → X} {r c : ℕ → ℝ}
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    (law : ∀ n, MeasurePreserving (F n) (μ n) (μ (n+1)))
    (hr : ∀ n, 0 < r n) (hc : ∀ n, 0 < c n)
    (mass : ∀ n z, c n ≤ (μ (n+1)).real (ball z (r n / 2)))
    {N : ℕ} (budget : 1 < ∑ n ∈ Finset.range N, c n) (x : X) :
    reach F r x N = univ := by
  have bound (n : ℕ) (hn : reach F r x n ≠ univ) :
      ∑ k ∈ Finset.range n, c k ≤ (μ n).real (reach F r x n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have step := MarkCapacity.growth (s := fun _ : Unit => reach F r x n)
        (transported (law n)) (hr n) (mass n) (fun _ => live hr x n) (fun _ => hn)
        (fun i j h => (h (Subsingleton.elim i j)).elim)
      have add : (μ n).real (reach F r x n) + c n ≤
          (μ (n+1)).real (reach F r x (n+1)) := by simpa only [iUnion_const,
            Fintype.card_unit, Nat.cast_one, one_mul, add_zero, reach] using step
      have prev : reach F r x n ≠ univ := by
        intro eq
        rw [eq,probReal_univ] at add
        have cap : (μ (n+1)).real (reach F r x (n+1)) ≤ 1 := by simp
        linarith [hc n]
      rw [Finset.sum_range_succ]
      exact (add_le_add_left (ih prev) _).trans add
  by_contra h
  have maxmass : (μ N).real (reach F r x N) ≤ 1 := by simp
  exact budget.not_ge ((bound N h).trans maxmass)

theorem uniform [CompactSpace X] [Nonempty X] (μ : Measure X)
    [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ] {e : ℝ} (he : 0 < e) :
    ∃ T : ℕ, ∀ N ≥ T, ∀ F : ℕ → X → X, (∀ i, MeasurePreserving (F i) μ μ) →
      ∀ x, reach F (fun _ => e) x N = univ := by
  obtain ⟨b,hb,mass⟩ := uniform_ball μ (half_pos he)
  obtain ⟨T,hT⟩ := exists_nat_gt (1/b)
  refine ⟨T,fun N hN F law x => accessible (c := fun _ => b) (fun _ => μ)
    law (fun _ => he) (fun _ => hb) (fun _ => mass) ?_ x⟩
  have h : 1 < N * b := (div_lt_iff₀ hb).mp (hT.trans_le (by exact_mod_cast hN))
  simpa using h

end
end DeepThought.MarkConservative
