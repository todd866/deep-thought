import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring

/-! Two smooth flows agree on the union of all coordinate hyperplanes in
parameter space. Off that union, their bounded readouts have opposite limits.
The odds are positive on the intended domain. The limiting readouts are
boundary values and need never be reached in finite time. -/
namespace DeepThought.HiddenFlow
open Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section

abbrev Base (n : ℕ) := Fin n → ℝ
abbrev State (n : ℕ) := Base n × ℝ

variable {n : ℕ}

def rate (x : Base n) := (∏ i, x i) ^ 2

def flow (s t : ℝ) (p : State n) : State n :=
  (p.1, p.2 * Real.exp (s * t * rate p.1))

def readout (p : State n) : ℝ := p.2 / (1 + p.2)

theorem rate_eq (x : Base n) : rate x = ∏ i, x i ^ 2 :=
  (Finset.prod_pow _ _ _).symm

theorem flow_zero (s : ℝ) (p : State n) : flow s 0 p = p := by
  simp [flow]

theorem flow_add (s t u : ℝ) (p : State n) :
    flow s t (flow s u p) = flow s (t + u) p := by
  simp only [flow, mul_add, add_mul, Real.exp_add]
  congr 1
  ring

theorem noncollision (s t : ℝ) : Function.Injective (flow (n := n) s t) := by
  intro p q h
  have h' := congrArg (flow s (-t)) h
  simpa only [flow_add, neg_add_cancel, flow_zero] using h'

theorem positive (s t : ℝ) {p : State n} (hp : 0 < p.2) :
    0 < (flow s t p).2 := mul_pos hp (Real.exp_pos _)

theorem bounded {p : State n} (hp : 0 < p.2) : readout p ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨div_pos hp (add_pos one_pos hp), (div_lt_one (add_pos one_pos hp)).mpr
    (lt_add_of_pos_left p.2 one_pos)⟩

theorem smooth_rate : ContDiff ℝ ∞ (rate (n := n)) := by
  have h : ContDiff ℝ ∞ (fun x : Base n => ∏ i, x i) :=
    contDiff_prod (f := fun i (x : Base n) => x i) (fun i _ => contDiff_apply ℝ _ i)
  exact h.pow 2

theorem smooth_flow (s : ℝ) :
    ContDiff ℝ ∞ (fun w : ℝ × State n => flow s w.1 w.2) := by
  have h : ContDiff ℝ ∞ (fun w : ℝ × State n => rate w.2.1) :=
    smooth_rate.comp contDiff_snd.fst
  exact contDiff_snd.fst.prodMk
    (contDiff_snd.snd.mul (((contDiff_const.mul contDiff_fst).mul h).exp))

theorem smooth_readout :
    ContDiffOn ℝ ∞ (readout (n := n)) {p | 0 < p.2} :=
  contDiff_snd.contDiffOn.div (contDiff_const.add contDiff_snd).contDiffOn
    (fun _ hp => (add_pos one_pos hp).ne')

def Slice (x : Base n) : Prop := ∃ i, x i = 0

theorem on_slice {p : State n} (h : Slice p.1) (s t : ℝ) : flow s t p = p := by
  obtain ⟨i, hi⟩ := h
  have zero : ∏ j, p.1 j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  simp [flow, rate, zero]

theorem zero_odds (s t : ℝ) (x : Base n) : flow s t (x, 0) = (x, 0) := by
  simp [flow]

/-- Even the full ambient derivative, including directions transverse to
the sampled slice, agrees with that of the identity at every sampled point. -/
theorem jacobian_on_slice {p : State n} (h : Slice p.1) (s t : ℝ) :
    fderiv ℝ (flow s t) p = fderiv ℝ (id : State n → State n) p := by
  obtain ⟨i, hi⟩ := h
  let P : State n → ℝ := fun q => ∏ j, q.1 j
  have hz : P p = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
  have ht : ContDiff ℝ ∞ P :=
    contDiff_prod (f := fun i (q : State n) => q.1 i) (fun i _ =>
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) i).comp contDiff_fst)
  have hd := (ht.differentiable (by simp) p).hasFDerivAt
  have hs : HasFDerivAt (fun q => rate q.1) (0 : State n →L[ℝ] ℝ) p := by
    change HasFDerivAt (fun q => P q ^ 2) _ _
    simpa only [Pi.mul_def, sq, hz, zero_smul, add_zero] using hd.mul hd
  have h1 := (differentiable_fst (𝕜 := ℝ) p).hasFDerivAt
  have h2 := (differentiable_snd (𝕜 := ℝ) p).hasFDerivAt
  have hz' : rate p.1 = 0 := by
    change P p ^ 2 = 0
    rw [hz, sq, zero_mul]
  have f : HasFDerivAt (flow s t) _ p := h1.prodMk (h2.mul (hs.const_mul (s * t)).exp)
  change _ = fderiv ℝ (fun q : State n => (q.1, q.2)) p
  rw [f.fderiv, (h1.prodMk h2).fderiv]
  simp [hz']

abbrev Record (n : ℕ) :=
  {p : State n // Slice p.1} → ℝ → State n × (State n →L[ℝ] State n)

def record (n : ℕ) (s : ℝ) : Record n :=
  fun p t => (flow s t p.val, fderiv ℝ (flow s t) p.val)

theorem same_record (n : ℕ) (s a : ℝ) : record n s = record n a := by
  funext p t
  simp only [record, on_slice p.property, jacobian_on_slice p.property]

theorem rate_pos {x : Base n} (hx : ∀ i, x i ≠ 0) : 0 < rate x := by
  rw [rate_eq]
  exact Finset.prod_pos (fun i _ => sq_pos_of_ne_zero (hx i))

/-- Any one positive-time measurement off the union of hyperplanes
distinguishes the candidate signs by the direction of the change in odds. -/
theorem separating_probe {p : State n} {t : ℝ} (hx : ∀ i, p.1 i ≠ 0)
    (hp : 0 < p.2) (ht : 0 < t) :
    (flow (-1) t p).2 < p.2 ∧ p.2 < (flow 1 t p).2 := by
  have pos := mul_pos ht (rate_pos hx)
  simp only [flow, one_mul, neg_mul]
  exact ⟨mul_lt_of_lt_one_right hp (Real.exp_lt_one_iff.mpr (neg_neg_of_pos pos)),
    lt_mul_of_one_lt_right hp (Real.one_lt_exp_iff.mpr pos)⟩

theorem limit_up {p : State n} (hx : ∀ i, p.1 i ≠ 0) (hp : 0 < p.2) :
    Tendsto (fun t => readout (flow 1 t p)) atTop (𝓝 1) := by
  have growth : Tendsto (fun t => (flow 1 t p).2) atTop atTop := by
    simp only [flow, one_mul]
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (rate_pos hx))).const_mul_atTop hp
  have inv := (tendsto_atTop_add_const_left atTop 1 growth).inv_tendsto_atTop
  have goal := (tendsto_const_nhds (x := (1 : ℝ))).sub inv
  rw [sub_zero] at goal
  apply goal.congr'
  exact Filter.Eventually.of_forall fun t => by
    change 1 - (1 + (flow 1 t p).2)⁻¹ = _
    rw [← one_div, one_sub_div (add_pos one_pos (positive 1 t hp)).ne', add_sub_cancel_left]
    rfl

theorem limit_down {p : State n} (hx : ∀ i, p.1 i ≠ 0) :
    Tendsto (fun t => readout (flow (-1) t p)) atTop (𝓝 0) := by
  have shrink : Tendsto (fun t => (flow (-1) t p).2) atTop (𝓝 0) := by
    simpa only [flow, neg_one_mul, neg_mul, one_mul, Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_mul_const (rate_pos hx))).const_mul p.2
  have h := shrink.div ((tendsto_const_nhds (x := (1 : ℝ))).add shrink) (by simp)
  rw [zero_div] at h
  exact h

theorem almost_everywhere (n : ℕ) :
    ∀ᵐ x : Base n ∂volume, ∀ r : ℝ, 0 < r →
      Tendsto (fun t => readout (flow 1 t (x, r))) atTop (𝓝 1) ∧
      Tendsto (fun t => readout (flow (-1) t (x, r))) atTop (𝓝 0) := by
  have regular : ∀ᵐ x : Base n ∂volume, ∀ i, x i ≠ 0 := by
    rw [volume_pi, ae_all_iff]
    intro i
    have h : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by simp [ae_iff]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure ℝ)) i).ae h
  exact regular.mono fun _ hx _ hr => ⟨limit_up hx hr, limit_down hx⟩

/-- A predictor may access every time map and ambient derivative on
all slice states, together with the test state. No such predictor is correct on both
flows at an off-slice state with positive odds. -/
theorem no_decoder {p : State n} (hx : ∀ i, p.1 i ≠ 0) (hp : 0 < p.2)
    (decode : Record n → State n → ℝ) :
    ¬ (Tendsto (fun t => readout (flow 1 t p)) atTop (𝓝 (decode (record n 1) p)) ∧
       Tendsto (fun t => readout (flow (-1) t p)) atTop (𝓝 (decode (record n (-1)) p))) := by
  rw [same_record n 1 (-1)]
  intro h
  exact one_ne_zero ((tendsto_nhds_unique (limit_up hx hp) h.1).trans
    (tendsto_nhds_unique h.2 (limit_down hx)))

end
end DeepThought.HiddenFlow
