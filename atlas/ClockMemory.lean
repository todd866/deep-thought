import ClockStarts

namespace DeepThought.ClockMemory
open DeepThought.ClockStarts MeasureTheory Filter
open scoped Classical
noncomputable section
variable {X : Type*} (F : X → X) (C : X → ℕ) (N e : ℕ)

def debt (x : X) := (width e : ℝ) - count F C N e (F x)

theorem loss (h : width e ≤ N) (x : X) :
    hit F C N e x ≤ hit F C N e (F^[length N e] x) + debt F C N e x := by
  unfold debt
  linarith [slide F C N e x, cap F C N e h x]

def both (k : ℕ) := good F C N e ∩ (F^[k * length N e] ⁻¹' good F C N e)

def streak (k : ℕ) : Set X := {x | ∀ j ≤ k, F^[j * length N e] x ∈ good F C N e}

theorem charge (h : width e ≤ N) (k : ℕ) (x : X) :
    hit F C N e x ≤ (streak F C N e k).indicator (fun _ => (1:ℝ)) x +
      ∑ j ∈ Finset.range k, debt F C N e (F^[j * length N e] x) := by
  have nn (j : ℕ) : 0 ≤ debt F C N e (F^[j * length N e] x) :=
    sub_nonneg.mpr (cap F C N e h _)
  by_cases a : x ∈ streak F C N e k
  · rw [Set.indicator_of_mem a]
    exact le_add_of_le_of_nonneg (by unfold hit; split <;> simp)
      (Finset.sum_nonneg fun j _ => nn j)
  rw [Set.indicator_of_notMem a,zero_add]
  change ¬ ∀ j ≤ k, F^[j * length N e] x ∈ good F C N e at a
  push Not at a
  obtain ⟨j,le,miss⟩ := a
  have step (r : ℕ) : hit F C N e x ≤ hit F C N e (F^[r * length N e] x) +
      ∑ t ∈ Finset.range r, debt F C N e (F^[t * length N e] x) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ,Nat.succ_mul,Nat.add_comm (r * length N e),
        Function.iterate_add_apply]
      linarith [loss F C N e h (F^[r * length N e] x)]
  have u := step j
  rw [show hit F C N e (F^[j * length N e] x) = 0 by simp [hit,miss],zero_add] at u
  exact u.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono le) (fun t _ _ => nn t))

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem consecutive (h : width e ≤ N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N e)) (k : ℕ) :
    μ.real (good F C N e) - k * ((width e : ℝ) - length N e * μ.real (good F C N e)) ≤
      μ.real (streak F C N e k) := by
  obtain ⟨i,q⟩ := average F C N e pres meas
  have shift (j : ℕ) :
      Integrable (fun x => debt F C N e (F^[j * length N e] x)) μ ∧
      (∫ x, debt F C N e (F^[j * length N e] x) ∂μ) =
        (width e : ℝ) - length N e * μ.real (good F C N e) := by
    let G := F^[j * length N e + 1]
    have pg : MeasurePreserving G μ μ := pres.iterate _
    have ig : Integrable (fun x => count F C N e (G x)) μ := by
      unfold count
      apply integrable_finsetSum
      intro n _
      exact (integrable_const (1:ℝ)).indicator (((pres.iterate n).comp pg).measurable meas)
    have a := integral_map pg.measurable.aemeasurable
      (show AEStronglyMeasurable (count F C N e) (Measure.map G μ) by
        rw [pg.map_eq]; exact i.aestronglyMeasurable)
    rw [pg.map_eq,q] at a
    unfold debt
    simp only [← Function.iterate_succ_apply']
    refine ⟨(integrable_const _).sub ig, ?_⟩
    rw [integral_sub (integrable_const _) ig,← a]
    simp
  have m : MeasurableSet (streak F C N e k) := by
    have eq : streak F C N e k = ⋂ j : ℕ, ⋂ _ : j ≤ k, F^[j * length N e] ⁻¹' good F C N e := by
      ext; simp [streak]
    rw [eq]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (pres.iterate _).measurable meas
  have b := integral_mono ((integrable_const (1:ℝ)).indicator meas)
    (((integrable_const (1:ℝ)).indicator m).add
      (integrable_finsetSum (Finset.range k) (fun j _ => (shift j).1))) (charge F C N e h k)
  simp only [Pi.add_apply] at b
  rw [integral_add ((integrable_const _).indicator m)
        (integrable_finsetSum (Finset.range k) (fun j _ => (shift j).1)),
      integral_finsetSum _ (fun j _ => (shift j).1), integral_indicator meas,
      integral_indicator m, setIntegral_const, setIntegral_const] at b
  simp [fun j => (shift j).2] at b
  linarith

theorem memory (h : width e ≤ N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N e)) (k : ℕ) :
    μ.real (good F C N e) - k * ((width e : ℝ) - length N e * μ.real (good F C N e)) ≤
      μ.real (both F C N e k) := by
  apply (consecutive F C N e h pres meas k).trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  exact ⟨by simpa using hx 0 (Nat.zero_le _),hx k le_rfl⟩

theorem decorrelation_cost (h : width e ≤ N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N e)) (k : ℕ) (δ : ℝ)
    (d : μ.real (both F C N e k) ≤ μ.real (good F C N e)^2 + δ) :
    μ.real (good F C N e) * (1 - μ.real (good F C N e)) ≤
      k * ((width e : ℝ) - length N e * μ.real (good F C N e)) + δ := by
  linarith [memory F C N e h pres meas k]

theorem mixing_strict (h : width e ≤ N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N e))
    (mix : Tendsto (fun k => μ.real (both F C N e k)) atTop
      (nhds (μ.real (good F C N e)^2))) :
    length N e * μ.real (good F C N e) < width e := by
  apply lt_of_le_of_ne (stationary F C N e h pres meas)
  intro sat
  have lower : μ.real (good F C N e) ≤ μ.real (good F C N e)^2 := by
    apply ge_of_tendsto mix
    exact Eventually.of_forall fun k => by simpa [sat] using memory F C N e h pres meas k
  have w : (0:ℝ) < width e := by unfold width; positivity
  have l : (width e : ℝ) < length N e := by
    exact_mod_cast (show width e < length N e by unfold length; unfold width at *; omega)
  have pos := pos_of_mul_pos_right (sat.symm ▸ w : (0:ℝ) < length N e * μ.real (good F C N e))
    (by positivity : (0:ℝ) ≤ length N e)
  have small : μ.real (good F C N e) < 1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ length N e)
    rw [sat,mul_one]
    exact l
  nlinarith
end
end DeepThought.ClockMemory
