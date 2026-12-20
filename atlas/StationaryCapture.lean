import BeatCapture

namespace DeepThought.StationaryCapture
open DeepThought.BeatCapture MeasureTheory Filter
noncomputable section

def level (x : ℝ) := |1-x-x^2|
def drift (x : ℝ) := level x * x * (1-x)

theorem identity {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) :
    level (f x) - level x = drift x := by
  have p := mul_nonneg h.1 (sub_nonneg.mpr h.2)
  unfold drift level
  rw [show 1-f x-(f x)^2 = -(1-x-x^2)*(1+x*(1-x)) by unfold f; ring,
      abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ 1+x*(1-x) by linarith)]
  ring

theorem nonneg {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : 0 ≤ drift x :=
  mul_nonneg (mul_nonneg (abs_nonneg _) h.1) (sub_nonneg.mpr h.2)

theorem bounded {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : level x ≤ 1 := by
  obtain ⟨a,b⟩ := h
  rw [level,abs_le]
  constructor <;> nlinarith

theorem stable {x y : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) (k : y ∈ Set.Icc (0:ℝ) 1) :
    level x - level y ≤ 3*|x-y| := by
  obtain ⟨a,b⟩ := h
  obtain ⟨c,d⟩ := k
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show 1-x-x^2-(1-y-y^2) = (y-x)*(1+x+y) by ring,abs_mul,abs_sub_comm y x,
    abs_of_nonneg (show 0 ≤ 1+x+y by linarith)]
  nlinarith [mul_nonneg (abs_nonneg (x-y)) (show 0 ≤ 2-x-y by linarith)]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω → Ω} {X : Ω → ℝ}

theorem flux (ht : MeasurePreserving T μ μ) {A : Set Ω} (ha : MeasurableSet A) :
    μ.real ((T ⁻¹' A) \ A) = μ.real (A \ (T ⁻¹' A)) := by
  have p := measureReal_inter_add_sdiff (μ := μ) (s := T ⁻¹' A) ha
  have q := measureReal_inter_add_sdiff (μ := μ) (s := A) (ht.measurable ha)
  have e : μ.real (T ⁻¹' A) = μ.real A := by
    simp only [measureReal_def,ht.measure_preimage ha.nullMeasurableSet]
  rw [Set.inter_comm,e] at p
  linarith

theorem cost (ht : MeasurePreserving T μ μ) (hm : Measurable X)
    (hx : ∀ w, X w ∈ Set.Icc (0:ℝ) 1) :
    (∫ w, drift (X w) ∂μ) ≤ 3 * ∫ w, |X (T w)-f (X w)| ∂μ := by
  have hi (Y : Ω → ℝ) (hy : Measurable Y) (hr : ∀ w, Y w ∈ Set.Icc (0:ℝ) 1) :
      Integrable (fun w => level (Y w)) μ := by
    apply (integrable_const (1:ℝ)).mono'
    · unfold level; fun_prop
    · exact Eventually.of_forall fun w => by
        simpa [Real.norm_eq_abs,level] using bounded (hr w)
  have i := hi X hm hx
  have j := hi (X ∘ T) (hm.comp ht.measurable) (fun w => hx (T w))
  have hf : Measurable f := by unfold f; fun_prop
  have l := hi (f ∘ X) (hf.comp hm) (fun w => inside (hx w))
  have eq : (∫ w, level (X (T w)) ∂μ) = ∫ w, level (X w) ∂μ := by
    have e := integral_map ht.measurable.aemeasurable
      (show AEStronglyMeasurable (fun w => level (X w)) (Measure.map T μ) by
        rw [ht.map_eq]; exact i.aestronglyMeasurable)
    rw [ht.map_eq] at e
    exact e.symm
  have err : Integrable (fun w => |X (T w)-f (X w)|) μ := by
    apply (integrable_const (1:ℝ)).mono'
    · unfold f; have := ht.measurable; fun_prop
    · apply Eventually.of_forall
      intro w
      obtain ⟨a,b⟩ := hx (T w)
      obtain ⟨c,d⟩ := inside (hx w)
      simp only [Real.norm_eq_abs,abs_abs,abs_le]
      constructor <;> linarith
  simp only [Function.comp_def] at j l
  simp_rw [← identity (hx _)]
  rw [integral_sub l i,← eq,← integral_sub l j,← integral_const_mul]
  exact integral_mono (l.sub j) (err.const_mul _) fun w => by
    simpa only [abs_sub_comm] using stable (inside (hx w)) (hx (T w))

theorem finiteDrift (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : Measurable X)
    (hx : ∀ w, X w ∈ Set.Icc (0:ℝ) 1) : Integrable (fun w => drift (X w)) μ := by
  apply (integrable_const (1:ℝ)).mono'
  · unfold drift level; fun_prop
  · apply Eventually.of_forall
    intro w
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg (hx w)),← identity (hx w)]
    have b := bounded (inside (hx w))
    have l : 0 ≤ level (X w) := abs_nonneg _
    linarith

theorem concentration (ht : MeasurePreserving T μ μ) (hm : Measurable X)
    (hx : ∀ w, X w ∈ Set.Icc (0:ℝ) 1) (τ : ℝ) :
    μ.real {w | τ ≤ drift (X w)} * τ ≤ 3 * ∫ w, |X (T w)-f (X w)| ∂μ := by
  let A := {w | τ ≤ drift (X w)}
  have ha : MeasurableSet A := by
    unfold A drift level
    exact measurableSet_le measurable_const (by fun_prop)
  refine le_trans ?_ (cost ht hm hx)
  rw [← smul_eq_mul,← integral_indicator_const τ ha]
  apply integral_mono ((integrable_const τ).indicator ha) (finiteDrift μ hm hx)
  intro w
  by_cases h : w ∈ A
  · rw [Set.indicator_of_mem h]; exact h
  · rw [Set.indicator_of_notMem h]; exact nonneg (hx w)

theorem support (ht : MeasurePreserving T μ μ) (hm : Measurable X)
    (hx : ∀ w, X w ∈ Set.Icc (0:ℝ) 1) (law : ∀ w, X (T w) = f (X w)) :
    ∀ᵐ w ∂μ, X w = 0 ∨ X w = 1 ∨ X w + (X w)^2 = 1 := by
  have h := cost ht hm hx
  simp [law] at h
  have nn : 0 ≤ᵐ[μ] fun w => drift (X w) := Eventually.of_forall fun w => nonneg (hx w)
  have ae := (integral_eq_zero_iff_of_nonneg_ae nn (finiteDrift μ hm hx)).mp
    (le_antisymm h (integral_nonneg_of_ae nn))
  filter_upwards [ae] with w hw
  change drift (X w) = 0 at hw
  simp only [drift,level,mul_eq_zero,abs_eq_zero] at hw
  rcases hw with (h|h)|h
  · exact Or.inr (Or.inr (by linarith))
  · exact Or.inl h
  · exact Or.inr (Or.inl (by linarith))

omit [IsProbabilityMeasure μ] in
theorem balanced (ht : MeasurePreserving T μ μ) (hm : Measurable X)
    (law : ∀ w, X (T w) = f (X w)) :
    μ {w | X w = 0} = μ {w | X w = 1} := by
  have h : MeasurableSet {w | X w = 1} := measurableSet_eq_fun hm measurable_const
  rw [← ht.measure_preimage h.nullMeasurableSet]
  congr 1
  ext w
  simp [law,f]

theorem noEntry (ht : MeasurePreserving T μ μ) (hm : Measurable X)
    (hx : ∀ w, X w ∈ Set.Icc (0:ℝ) 1) (err : ∀ w, |X (T w)-f (X w)| ≤ 3/80) :
    let A := {w | low (X w) ∨ high (X w)}
    μ.real ((T ⁻¹' A) \ A) = 0 := by
  intro A
  have ha : MeasurableSet A :=
    (measurableSet_le hm measurable_const).union (measurableSet_le measurable_const hm)
  have sub : A ⊆ T ⁻¹' A := by
    intro w h
    have s := swap (hx w) (err w)
    exact h.elim (fun a => Or.inr (s.1 a)) (fun a => Or.inl (s.2 a))
  rw [flux ht ha,Set.sdiff_eq_empty.mpr sub]
  simp

theorem finiteWindow (x : ℕ → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (N : ℕ) :
    (∑ i ∈ Finset.range N, drift (x i)) ≤
      1 + 3 * ∑ i ∈ Finset.range N, |x (i+1) - f (x i)| := by
  have step (i : ℕ) : drift (x i) ≤ level (x (i+1)) - level (x i) +
      3 * |x (i+1) - f (x i)| := by
    have s := stable (inside (hx i)) (hx (i+1))
    rw [abs_sub_comm] at s
    linarith [identity (hx i)]
  refine (Finset.sum_le_sum (s := Finset.range N) (fun i _ => step i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_range_sub (fun i => level (x i))]
  have h : 0 ≤ level (x 0) := abs_nonneg _
  linarith [bounded (hx N)]

end
end DeepThought.StationaryCapture
