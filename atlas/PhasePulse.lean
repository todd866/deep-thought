import PhasePath

namespace DeepThought.PhasePulse
noncomputable section
open Classical Filter Topology

def gate (p : ℤ → Prop) (f : ℝ → ℝ) (t : ℝ) := if p ⌊t⌋ then f t else 0

theorem fixed {x : ℝ} (h : x ≠ (⌊x⌋ : ℝ)) : ∀ᶠ t in 𝓝 x, ⌊t⌋ = ⌊x⌋ := by
  have a : (⌊x⌋ : ℝ) < x := (Int.floor_le x).lt_of_ne (Ne.symm h)
  filter_upwards [Ioo_mem_nhds a (Int.lt_floor_add_one x)] with t ht
  exact Int.floor_eq_iff.mpr ⟨ht.1.le,ht.2⟩

theorem bound (p : ℤ → Prop) (f : ℝ → ℝ) (t : ℝ) : ‖gate p f t‖ ≤ ‖f t‖ := by
  unfold gate
  split <;> simp

theorem zero (p : ℤ → Prop) {f : ℝ → ℝ} {t : ℝ} (h : f t = 0) :
    gate p f t = 0 := by simp [gate,h]

theorem regular (p : ℤ → Prop) {f : ℝ → ℝ} (cf : Continuous f)
    (zf : ∀ n : ℤ, f n = 0) : Continuous (gate p f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = (⌊x⌋ : ℝ)
  · have a : f x = 0 := h.symm ▸ zf ⌊x⌋
    rw [ContinuousAt,zero p a]
    apply squeeze_zero_norm (bound p f)
    simpa [ContinuousAt,a] using (cf.continuousAt (x:=x)).norm
  have e : (fun t => if p ⌊x⌋ then f t else (0:ℝ)) =ᶠ[𝓝 x] gate p f := by
    filter_upwards [fixed h] with t ht
    simp [gate,ht]
  apply ContinuousAt.congr _ e
  by_cases u : p ⌊x⌋ <;> simp [u,cf.continuousAt,continuousAt_const]

theorem smoothGate (p : ℤ → Prop) {f g : ℝ → ℝ} (df : ∀ x, HasDerivAt f (g x) x)
    (zf : ∀ n : ℤ, f n = 0) (zg : ∀ n : ℤ, g n = 0) (x : ℝ) :
    HasDerivAt (gate p f) (gate p g x) x := by
  by_cases h : x = (⌊x⌋ : ℝ)
  · have a : f x = 0 := by rw [h]; exact zf _
    have b : g x = 0 := by rw [h]; exact zg _
    have u := df x
    rw [b,hasDerivAt_iff_tendsto_slope_zero,a] at u
    rw [zero p b,hasDerivAt_iff_tendsto_slope_zero,zero p a]
    apply squeeze_zero_norm _ (show Tendsto (fun t => ‖t⁻¹ • (f (x+t)-0)‖)
      (𝓝[≠] (0:ℝ)) (𝓝 0) by simpa using u.norm)
    intro t
    simp only [sub_zero,norm_smul]
    exact mul_le_mul_of_nonneg_left (bound p f _) (norm_nonneg _)
  by_cases v : p ⌊x⌋
  · rw [gate,ite_eq_left v]
    apply (df x).congr_of_eventuallyEq
    filter_upwards [fixed h] with t ht
    simp [gate,ht,v]
  · rw [gate,ite_eq_right v]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [fixed h] with t ht
    simp [gate,ht,v]

def pulse (x : ℝ) := Real.sin (x*Real.pi)^2
def speed (x : ℝ) := 2*Real.sin (x*Real.pi)*Real.cos (x*Real.pi)*Real.pi

theorem derivative (x : ℝ) : HasDerivAt pulse (speed x) x := by
  unfold pulse speed
  convert (((hasDerivAt_id' x).mul_const Real.pi).sin.pow 2) using 1
  norm_num
  ring

theorem rest (n : ℤ) : pulse n = 0 ∧ speed n = 0 := by
  simp [pulse,speed,Real.sin_int_mul_pi]

theorem peak (n : ℤ) : pulse (n+1/2) = 1 := by
  rw [pulse,show ((n:ℝ)+1/2)*Real.pi = n*Real.pi+Real.pi/2 by ring,Real.sin_add]
  simpa [Real.sin_int_mul_pi] using Real.sin_sq_add_cos_sq ((n:ℝ)*Real.pi)

theorem range (x : ℝ) : 0 ≤ pulse x ∧ pulse x ≤ 1 := by
  unfold pulse
  exact ⟨sq_nonneg _,by nlinarith [Real.sin_sq_add_cos_sq (x*Real.pi),sq_nonneg (Real.cos (x*Real.pi))]⟩

end
end DeepThought.PhasePulse
