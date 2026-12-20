import Mathlib

namespace DeepThought.SmoothFold
open Real
noncomputable section

def signed (y : ℝ) := expNegInvGlue y - expNegInvGlue (-y)
def folded (y : ℝ) := expNegInvGlue y + expNegInvGlue (-y)
def loop (t : ℝ) := (cos t, signed (sin t))
def arc (t : ℝ) := (cos t, folded (sin t))
def read (p : ℝ × ℝ) := (p.1, |p.2|)

theorem smooth (n : ℕ) : ContDiff ℝ n loop ∧ ContDiff ℝ n arc := by
  have a : ContDiff ℝ n (fun t => expNegInvGlue (sin t)) :=
    expNegInvGlue.contDiff.comp Real.contDiff_sin
  have b : ContDiff ℝ n (fun t => expNegInvGlue (-sin t)) :=
    expNegInvGlue.contDiff.comp Real.contDiff_sin.neg
  exact ⟨Real.contDiff_cos.prodMk (a.sub b),Real.contDiff_cos.prodMk (a.add b)⟩

lemma magnitude (y : ℝ) : |signed y| = folded y := by
  rcases le_total y 0 with h|h
  · simp [signed,folded,expNegInvGlue.zero_of_nonpos h,
      abs_of_nonneg (expNegInvGlue.nonneg (-y))]
  · simp [signed,folded,expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr h),
      abs_of_nonneg (expNegInvGlue.nonneg y)]

theorem invisible (t : ℝ) : read (loop t) = read (arc t) := by
  simp [read,loop,arc,← magnitude]

def embed (z : Circle) := ((z : ℂ).re, signed (z : ℂ).im)
abbrev Segment := Set.Icc (-1:ℝ) 1
def graph (x : Segment) := (x.val, folded (√(1-x.val^2)))

lemma point (t : ℝ) : embed (Circle.exp t) = loop t := by
  simp [embed,loop,Circle.coe_exp,Complex.exp_re,Complex.exp_im]

lemma oddSign (x : ℝ) : signed (-x) = -signed x := by simp [signed]

lemma zeroSigned (x : ℝ) (h : signed x = 0) : x = 0 := by
  unfold signed at h
  rcases lt_trichotomy x 0 with l|e|r
  · rw [expNegInvGlue.zero_of_nonpos l.le] at h
    linarith [expNegInvGlue.pos_of_pos (neg_pos.mpr l)]
  · exact e
  · rw [expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr r.le)] at h
    linarith [expNegInvGlue.pos_of_pos r]

theorem embedding : Topology.IsClosedEmbedding embed := by
  have h : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 1)).continuous
  have hc : Continuous embed := by unfold embed signed; fun_prop
  apply hc.isClosedEmbedding
  intro z w e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  apply Subtype.ext
  apply Complex.ext a
  have norm (p : Circle) : (p:ℂ).re^2 + (p:ℂ).im^2 = 1 := by
    have g := Complex.sq_norm (p:ℂ)
    rw [Circle.norm_coe,Complex.normSq_apply] at g
    nlinarith
  have sq : (z:ℂ).im^2 = (w:ℂ).im^2 := by
    have g := norm z
    rw [a] at g
    linarith [norm w]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · exact h
  · rw [h,oddSign] at b
    have hz := zeroSigned (w:ℂ).im (by linarith)
    linarith

theorem loopTopology : Nonempty (Circle ≃ₜ Set.range loop) := by
  have e : Set.range embed = Set.range loop := by
    ext p
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨t,rfl⟩ := Circle.exp_surjective z
      exact ⟨t,(point t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨Circle.exp t,point t⟩
  exact ⟨embedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr e)⟩

theorem arcTopology : Nonempty (Segment ≃ₜ Set.range arc) := by
  have h : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 1)).continuous
  have hc : Continuous graph := by unfold graph folded; fun_prop
  have inj : Function.Injective graph := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
  have e : Set.range graph = Set.range arc := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨arccos x.val,by simp [graph,arc,cos_arccos x.property.1 x.property.2,sin_arccos]⟩
    · rintro ⟨t,rfl⟩
      refine ⟨⟨cos t,neg_one_le_cos t,cos_le_one t⟩,?_⟩
      have q : 1-cos t^2 = sin t^2 := by linarith [sin_sq_add_cos_sq t]
      simp only [graph,arc,q,Real.sqrt_sq_eq_abs]
      rcases le_total 0 (sin t) with a|a
      · rw [abs_of_nonneg a]
      · simp [abs_of_nonpos a,folded,add_comm]
  exact ⟨(hc.isClosedEmbedding inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr e)⟩

theorem analyticRigidity (f g : ℝ → ℝ) (hf : AnalyticOnNhd ℝ f Set.univ)
    (hg : AnalyticOnNhd ℝ g Set.univ) (h : ∀ t, |f t| = |g t|) :
    f = g ∨ f = -g := by
  by_cases e : f = g
  · exact Or.inl e
  right
  obtain ⟨t,ht⟩ := Function.ne_iff.mp e
  have u := ((hf t (Set.mem_univ t)).continuousAt.sub
    (hg t (Set.mem_univ t)).continuousAt).eventually_ne (sub_ne_zero.mpr ht)
  have v : Filter.EventuallyEq (nhds t) f (-g) := by
    filter_upwards [u] with x hx
    exact (abs_eq_abs.mp (h x)).resolve_left (sub_ne_zero.mp hx)
  exact funext fun x => hf.eqOn_of_preconnected_of_eventuallyEq hg.neg
    isPreconnected_univ (Set.mem_univ t) v (Set.mem_univ x)

theorem manyChannels (ι : Type) :
    Nonempty ((ι → Circle) ≃ₜ (ι → Set.range loop)) ∧
    Nonempty ((ι → Segment) ≃ₜ (ι → Set.range arc)) ∧
    ∀ t : ι → ℝ, (fun i => read (loop (t i))) = (fun i => read (arc (t i))) := by
  obtain ⟨l⟩ := loopTopology
  obtain ⟨a⟩ := arcTopology
  exact ⟨⟨Homeomorph.piCongrRight (fun _ => l)⟩,⟨Homeomorph.piCongrRight (fun _ => a)⟩,
    fun t => funext fun i => invisible (t i)⟩

theorem different : IsEmpty (Set.range loop ≃ₜ Set.range arc) := by
  obtain ⟨l⟩ := loopTopology
  obtain ⟨a⟩ := arcTopology
  constructor
  intro e
  let j := (l.trans e).trans a.symm
  let f : Circle → ℝ := fun z => (j z).val
  have hf : Continuous f := continuous_subtype_val.comp j.continuous
  let g := fun t : ℝ => f (Circle.exp t) - f (-(Circle.exp t))
  have hg : Continuous g := by unfold g; fun_prop
  have ep : Circle.exp π = -1 := by
    apply Subtype.ext
    simp [Circle.coe_exp,Complex.exp_pi_mul_I]
  have ends : g π = -g 0 := by simp [g,ep]
  have hex : ∃ t, g t = 0 := by
    rcases le_total (g 0) 0 with h|h
    · obtain ⟨t,_,he⟩ := intermediate_value_Icc Real.pi_pos.le hg.continuousOn
        (show (0:ℝ) ∈ Set.Icc (g 0) (g π) from ⟨h,by linarith⟩)
      exact ⟨t,he⟩
    · obtain ⟨t,_,he⟩ := intermediate_value_Icc' Real.pi_pos.le hg.continuousOn
        (show (0:ℝ) ∈ Set.Icc (g π) (g 0) from ⟨by linarith,h⟩)
      exact ⟨t,he⟩
  obtain ⟨t,ht⟩ := hex
  have hz : Circle.exp t = -(Circle.exp t) := j.injective (Subtype.ext (sub_eq_zero.mp ht))
  have hc : (Circle.exp t : ℂ) = -(Circle.exp t : ℂ) := congrArg (fun z : Circle => (z : ℂ)) hz
  have he : (Circle.exp t : ℂ) = 0 := by linear_combination hc / 2
  have hn := Circle.norm_coe (Circle.exp t)
  rw [he,norm_zero] at hn
  exact zero_ne_one hn

end
end DeepThought.SmoothFold
