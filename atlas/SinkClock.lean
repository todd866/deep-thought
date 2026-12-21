import HiddenTicks
namespace DeepThought.SinkClock
open DeepThought.HiddenTicks Real Filter Topology
noncomputable section

/-- k = capture rate, g = dephasing rate, w = angular frequency.
z combines initial coherence and a fixed detector phase. -/
def pole (k g w : ℝ) : ℂ := ↑(k+g) + Complex.I * ↑w
def gain (k g w : ℝ) : ℂ := (k : ℂ) / pole k g w
def live (k t : ℝ) := exp (-k*t)
def bias (k g w : ℝ) (z : ℂ) (t : ℝ) :=
  (z * gain k g w * (1 - wave (k+g) w t)).re
def sink (k g w : ℝ) (z : ℂ) (t : ℝ) := (1 - live k t + bias k g w z t)/2

variable {k g w : ℝ}

theorem pole_ne (hk : 0 < k) (hg : 0 ≤ g) : pole k g w ≠ 0 := by
  intro h
  have a := congrArg Complex.re h
  simp [pole] at a
  linarith

theorem fresh (k g w : ℝ) (z : ℂ) : sink k g w z 0 = 0 := by
  simp [sink, live, bias, wave]

theorem conserve (k g w : ℝ) (z : ℂ) (t : ℝ) :
    live k t + sink k g w z t + sink k g w (-z) t = 1 := by
  simp only [sink, bias, neg_mul, Complex.neg_re]
  ring

theorem bias_rate (hk : 0 < k) (hg : 0 ≤ g) (w : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (bias k g w z) (k*(z*wave (k+g) w t).re) t := by
  have h := ((wave_deriv (k+g) w t).const_sub 1).const_mul (z * gain k g w)
  have e : z * gain k g w * -((-(↑(k+g) : ℂ) - Complex.I*↑w)*wave (k+g) w t) =
      (k : ℂ)*(z*wave (k+g) w t) := by
    have p := pole_ne (w := w) hk hg
    unfold gain
    field_simp
    unfold pole
    ring
  rw [e] at h
  have a : ((k : ℂ)*(z*wave (k+g) w t)).re = k*(z*wave (k+g) w t).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← a]
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

theorem write_rate (hk : 0 < k) (hg : 0 ≤ g) (w : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (sink k g w z) (k/2*(live k t + (z*wave (k+g) w t).re)) t := by
  have a := (((hasDerivAt_id' t).const_mul (-k)).exp.const_sub 1).add (bias_rate hk hg w z t)
  unfold sink live
  convert a.div_const 2 using 1
  ring

theorem durable (hk : 0 < k) (hg : 0 ≤ g) (w : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    MonotoneOn (sink k g w z) (Set.Ici 0) := by
  have d := write_rate hk hg w z
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact fun t _ => (d t).continuousAt.continuousWithinAt
  · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
  intro t ht
  have pos : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
  rw [(d t).deriv]
  apply mul_nonneg (by positivity)
  have h := Complex.abs_re_le_norm (z*wave (k+g) w t)
  rw [norm_mul, amplitude] at h
  have a := mul_le_of_le_one_left (exp_pos (-(k+g)*t)).le hz
  have b : exp (-(k+g)*t) ≤ live k t := by
    rw [live, Real.exp_le_exp]
    nlinarith
  linarith [neg_le_abs (z*wave (k+g) w t).re]

theorem final_record (hk : 0 < k) (hg : 0 ≤ g) (w : ℝ) (z : ℂ) :
    Tendsto (sink k g w z) atTop (𝓝 ((1 + (z*gain k g w).re)/2)) := by
  have l : Tendsto (live k) atTop (𝓝 0) := by
    unfold live
    simp only [neg_mul]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
  have e := ((fades (k+g) w (by positivity)).const_sub 1).const_mul (z*gain k g w)
  have b := (Complex.continuous_re.tendsto _).comp e
  unfold sink bias
  simpa only [Function.comp_def, sub_zero, mul_one] using
    (((l.const_sub 1).add b).div_const 2)

theorem fixed_gain (k g w : ℝ) :
    (gain k g w).re = k*(k+g)/((k+g)^2+w^2) := by
  simp [gain, pole, Complex.div_re, Complex.normSq_apply, sq]

theorem norm_gain (k g w : ℝ) :
    ‖gain k g w‖^2 = k^2/((k+g)^2+w^2) := by
  rw [gain, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.sq_norm]
  simp [pole, Complex.normSq_apply, sq]

theorem fixed_improvement (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (w : ℝ) :
    (gain k a w).re < (gain k b w).re ↔ (k+a)*(k+b) < w^2 := by
  have hb : 0 < b := by linarith
  rw [fixed_gain, fixed_gain, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : 0 < k*(b-a) := mul_pos hk (sub_pos.mpr hab)
  conv_rhs => rw [← mul_lt_mul_iff_right₀ h]
  constructor <;> intro u <;> linarith only [u]

theorem peak (hk : 0 < k) (hg : 0 ≤ g) (hw : 0 < w) :
    (gain k g w).re ≤ k/(2*w) := by
  rw [fixed_gain, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg hk.le (sq_nonneg (k+g-w))]

theorem matched (k w : ℝ) (hw : 0 < w) :
    (gain k (w-k) w).re = k/(2*w) := by
  rw [fixed_gain, add_sub_cancel]
  field_simp
  ring

theorem best_phase (p : ℂ) :
    (∀ z : ℂ, ‖z‖ ≤ 1 → (z*p).re ≤ ‖p‖) ∧
    (∃ z : ℂ, ‖z‖ ≤ 1 ∧ (z*p).re = ‖p‖) := by
  constructor
  · intro z hz
    apply (Complex.re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hz
  · by_cases h : p = 0
    · exact ⟨1, by simp, by simp [h]⟩
    refine ⟨(‖p‖ : ℂ)/p, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
    · rw [div_mul_cancel₀ _ h, Complex.ofReal_re]

theorem optimized_declines (hk : 0 < k) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (w : ℝ) :
    ‖gain k b w‖ < ‖gain k a w‖ := by
  have hb : 0 < b := by linarith
  apply (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [norm_gain, norm_gain]
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  nlinarith

theorem unobserved (g w t : ℝ) (z : ℂ) : sink 0 g w z t = 0 := by
  simp [sink, live, bias, gain]

theorem unresolved (k g w t : ℝ) :
    wave (k+g) w t = (live k t : ℂ) * wave g w t := by
  have e : exp (-(k+g)*t) = live k t * exp (-g*t) := by
    rw [live, ← Real.exp_add]
    congr 1
    ring
  unfold wave
  simp only [e, Complex.ofReal_mul]
  ring

theorem capture (hk : 0 < k) (hg : 0 ≤ g) (w : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (sink k g w z) (k*live k t*((1 + (z*wave g w t).re)/2)) t := by
  have d := write_rate hk hg w z t
  rw [unresolved, ← mul_assoc, mul_comm z (live k t : ℂ), mul_assoc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at d
  convert d using 1
  ring

theorem common_blind (k g w t : ℝ) : sink k g w 0 t = (1 - live k t)/2 := by
  simp [sink, bias]

theorem readout_prob (hk : 0 < k) (hg : 0 ≤ g) (w : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) : sink k g w z t ∈ Set.Icc (0:ℝ) (1-live k t) := by
  have h (p : ℂ) (hp : ‖p‖ ≤ 1) : 0 ≤ sink k g w p t := by
    rw [← fresh k g w p]
    exact durable hk hg w p hp (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  exact ⟨h z hz, by linarith [conserve k g w z t, h (-z) (by simpa using hz)]⟩

end
end DeepThought.SinkClock
