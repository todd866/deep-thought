import PopulationRigidity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace DeepThought.PopulationBudget
open Real PopulationGain PopulationWindow
noncomputable section
variable {n : ℕ}

def spread (s : Flow n) (x : ℝ) := variance (s.a x)/n
def budget (x c : ℝ) := 4*x*(1+x^2-2/c)

private theorem slope {x c d v : ℝ} (p : 0 < c) (hi : c ≤ 2)
    (low : 2/(1+x^2) ≤ c) (hv : 0 ≤ v)
    (speed : d^2+v*c^2 ≤ c^3*(2-c)) :
    v ≤ 4*(1+x^2-2/c)+4*x*(2*x+2*d/c^2) := by
  have pos : 0 ≤ 1+x^2-2/c := by
    rw [sub_nonneg,div_le_iff₀ p]
    linarith [(div_le_iff₀ (by positivity)).mp low]
  have h : v ≤ c^2*(x*(2*x+2*d/c^2)-(1+x^2-2/c)) := by
    field_simp
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos p)).mp
    nlinarith only [speed,sq_nonneg (x*c^2+d)]
  have a : 0 ≤ x*(2*x+2*d/c^2)-(1+x^2-2/c) :=
    nonneg_of_mul_nonneg_right (hv.trans h) (sq_pos_of_pos p)
  linarith [mul_le_mul_of_nonneg_right (show c^2 ≤ 4 by nlinarith) a]

private theorem change_bound (s : Flow n) (hn : 0 < n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (start : C (s.a 0) = 2)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ b, HasDerivAt (fun t => budget t (C (s.a t))) b x ∧ spread s x ≤ b := by
  have l := population hn s init start x hx
  have p : 0 < C (s.a x) := lt_of_lt_of_le (by positivity) l
  have d := gain_rate s x
  have v : 0 ≤ spread s x := by unfold spread variance; positivity
  refine ⟨_, ?_, slope p (range_gain hn _).2 l v (critical hn s init x)⟩
  have idd := hasDerivAt_id' x
  convert (idd.const_mul 4).mul (((idd.pow 2).const_add 1).sub
    ((hasDerivAt_const x (2:ℝ)).div d p.ne')) using 1
  · rfl
  norm_num
  ring_nf
  simp

/-- The variance integrated over any past interval spends the increase in budget. -/
theorem interval (s : Flow n) (hn : 0 < n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (start : C (s.a 0) = 2)
    {a T : ℝ} (ha : 0 ≤ a) (ht : a ≤ T) :
    (∫ x in a..T, spread s x) ≤ budget T (C (s.a T)) - budget a (C (s.a a)) := by
  rcases ht.eq_or_lt with rfl|lt
  · simp
  have ca (i : Fin n) : Continuous (fun x => s.a x i) :=
    continuous_iff_continuousAt.mpr fun x => (s.da x i).continuousAt
  have cv : Continuous (spread s) := by
    unfold spread variance C
    fun_prop
  let f := fun t => budget t (C (s.a t)) - ∫ x in a..t, spread s x
  have D (x : ℝ) (hx : 0 ≤ x) : ∃ d, HasDerivAt f d x ∧ 0 ≤ d := by
    obtain ⟨b,hb,h⟩ := change_bound s hn init start x hx
    have i := intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable a x)
      cv.stronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
    exact ⟨_,hb.sub i,sub_nonneg.mpr h⟩
  have cf : ContinuousOn f (Set.Icc a T) := fun x hx =>
    (D x (ha.trans hx.1)).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope f (deriv f) lt cf
    (fun x hx => (D x (ha.trans hx.1.le)).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨_,hd,h⟩ := D x (ha.trans hx.1.le)
  rw [← hd.deriv,dx] at h
  have q := (le_div_iff₀ (sub_pos.mpr lt)).mp h
  simp only [f,intervalIntegral.integral_same] at q
  linarith

theorem noisy (s : Flow n) (hn : 0 < n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (start : C (s.a 0) = 2)
    {T y e : ℝ} (ht : 0 ≤ T) (obs : |C (s.a T)-y| ≤ e) :
    (∫ x in (0:ℝ)..T, spread s x) ≤ budget T (y+e) := by
  have h := interval s hn init start le_rfl ht
  have p : 0 < C (s.a T) := lt_of_lt_of_le (by positivity) (population hn s init start T ht)
  have q : C (s.a T) ≤ y+e := by linarith [(abs_le.mp obs).2]
  simp only [budget, mul_zero, zero_mul, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) p q) _) (by positivity))

private theorem sharp {x c d v : ℝ} (hx : 0 < x) (p : 0 < c) (hi : c ≤ 2)
    (hv : 0 ≤ v) (speed : d^2+v*c^2 ≤ c^3*(2-c)) :
    v ≤ ((2*x+2*d/c^2)*x-(1+x^2-2/c))/x^2 := by
  have h : 0 ≤ x^2*c^2*(1-v)+2*x*d+c*(2-c) := by
    rcases hi.eq_or_lt with rfl|lt
    · have z : d = 0 := by nlinarith
      have u : v = 0 := by nlinarith
      rw [z,u]
      nlinarith
    have a : d^2 ≤ c^2*(c*(2-c))*(1-v) := by
      nlinarith only [speed,mul_nonneg (mul_nonneg hv (sq_nonneg c)) (sq_nonneg (1-c))]
    apply nonneg_of_mul_nonneg_right _ (mul_pos p (sub_pos.mpr lt))
    nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg x),
      sq_nonneg (x*d+c*(2-c))]
  apply (le_div_iff₀ (by positivity)).mpr
  field_simp
  linarith

/-- Switch bounds at 1/2, avoiding evaluation of D(t)/t at launch. -/
theorem long_window (s : Flow n) (hn : 0 < n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (start : C (s.a 0) = 2)
    {T y e : ℝ} (ht : 1/2 ≤ T) (obs : |C (s.a T)-y| ≤ e) :
    (∫ x in (0:ℝ)..T, spread s x) ≤ (1+T^2-2/(y+e))/T := by
  have pos : 0 < T := by linarith
  have p (x : ℝ) (hx : 0 < x) : 0 < C (s.a x) :=
    lt_of_lt_of_le (by positivity) (population hn s init start x hx.le)
  have q : C (s.a T) ≤ y+e := by linarith [(abs_le.mp obs).2]
  apply le_trans _ (div_le_div_of_nonneg_right
    (sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) (p T pos) q) _) pos.le)
  let f := fun t => (1+t^2-2/C (s.a t))/t - ∫ x in (0:ℝ)..t, spread s x
  have base : 0 ≤ f (1/2) := by
    have h := interval s hn init start le_rfl (show (0:ℝ) ≤ 1/2 by norm_num)
    unfold f
    unfold budget at h
    linarith
  suffices f (1/2) ≤ f T from sub_nonneg.mp (base.trans this)
  rcases ht.eq_or_lt with rfl|lt
  · exact le_rfl
  have ca (i : Fin n) : Continuous (fun x => s.a x i) :=
    continuous_iff_continuousAt.mpr fun x => (s.da x i).continuousAt
  have cv : Continuous (spread s) := by unfold spread variance C; fun_prop
  have D (x : ℝ) (hx : 1/2 ≤ x) : ∃ d, HasDerivAt f d x ∧ 0 ≤ d := by
    have px : 0 < x := by linarith
    have i := intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable 0 x)
      cv.stronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
    have idd := hasDerivAt_id' x
    have v : 0 ≤ spread s x := by unfold spread variance; positivity
    have h := sharp px (p x px) (range_gain hn _).2 v (critical hn s init x)
    refine ⟨_, ?_, sub_nonneg.mpr h⟩
    convert ((((idd.pow 2).const_add 1).sub ((hasDerivAt_const x (2:ℝ)).div
      (gain_rate s x) (p x px).ne')).div idd px.ne').sub i using 1
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub]
    ring
  have cf : ContinuousOn f (Set.Icc (1/2) T) := fun x hx =>
    (D x hx.1).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope f (deriv f) lt cf
    (fun x hx => (D x hx.1.le).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨_,hd,h⟩ := D x hx.1.le
  rw [← hd.deriv,dx] at h
  linarith [(le_div_iff₀ (sub_pos.mpr lt)).mp h]

end
end DeepThought.PopulationBudget
