import Mathlib

namespace DeepThought.PhaseArea

open Complex

/-- A bounded continuous angle cannot follow a rotating open half-plane. -/
theorem antiAlign (f : ℝ → ℝ) (hc : Continuous f) (B : ℝ)
    (bound : ∀ t, |f t| ≤ B) : ∃ t, f t - t = Real.pi := by
  have hb := (abs_nonneg (f 0)).trans (bound 0)
  have hp := Real.pi_pos
  have h : Continuous (fun t => t - f t) := continuous_id.sub hc
  obtain ⟨t,_,he⟩ := intermediate_value_Icc (f := fun t => t - f t)
    (show -B - Real.pi ≤ B by linarith) h.continuousOn
    (show -Real.pi ∈ Set.Icc (-B - Real.pi - f (-B - Real.pi)) (B - f B) from
      ⟨by linarith [(abs_le.mp (bound (-B - Real.pi))).1],
       by linarith [(abs_le.mp (bound B)).2]⟩)
  exact ⟨t,by linarith⟩

theorem productProjection (a z : ℂ) (t : ℝ) :
    (a * z * exp (-(t:ℂ)*I)).re =
      ‖a‖ * ‖z‖ * Real.cos (a.arg + z.arg - t) := by
  have eq : a*z*exp (-(t:ℂ)*I) =
      ↑‖a‖ * ↑‖z‖ * exp ((↑(a.arg+z.arg-t : ℝ) : ℂ)*I) := by
    push_cast
    rw [sub_mul, add_mul, sub_eq_add_neg, exp_add, exp_add, ← neg_mul]
    calc
      _ = (↑‖a‖ * exp (↑a.arg*I)) * (↑‖z‖ * exp (↑z.arg*I)) * exp (-(t:ℂ)*I) := by
        rw [norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I]
      _ = _ := by ring
  rw [eq, ← ofReal_mul, Complex.mul_re, exp_ofReal_mul_I_re]
  simp

theorem areaDrop (a z : ℝ → ℂ) (ha : Continuous a) (hz : Continuous z)
    (left : ∀ t, -(1/2:ℝ) ≤ (a t).re)
    (right : ∀ t, 0 < (z t).re)
    (turn : ∀ t, 0 < (a t * z t * exp (-(t:ℂ)*I)).re) :
    ∃ t, ‖a t‖ ≤ 1/2 := by
  by_contra! big
  have harg : Continuous (fun t => (a t).arg) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    refine (Complex.continuousAt_arg ?_).comp ha.continuousAt
    rw [mem_slitPlane_iff]
    by_contra! h
    have eq : a t = ((a t).re : ℂ) := by apply Complex.ext <;> simp [h.2]
    have hn := big t
    rw [eq, norm_real, Real.norm_eq_abs] at hn
    exact (not_lt_of_ge (abs_le.mpr ⟨left t, by linarith [h.1]⟩)) hn
  have zarg : Continuous (fun t => (z t).arg) :=
    continuous_iff_continuousAt.mpr fun t =>
      (continuousAt_arg (mem_slitPlane_iff.mpr (Or.inl (right t)))).comp hz.continuousAt
  obtain ⟨t,ht⟩ := antiAlign (fun t => (a t).arg + (z t).arg) (harg.add zarg) (2*Real.pi) (by
    intro t
    apply abs_le.mpr
    have x := arg_mem_Ioc (a t)
    have y := arg_mem_Ioc (z t)
    constructor <;> linarith [x.1,x.2,y.1,y.2])
  have bad := turn t
  rw [productProjection, ht, Real.cos_pi] at bad
  nlinarith [mul_nonneg (norm_nonneg (a t)) (norm_nonneg (z t))]

/-- The antilinear part can only reduce the positive determinant. -/
theorem contraction (a z b : ℝ → ℂ) (ha : Continuous a) (hz : Continuous z)
    (left : ∀ t, -(1/2:ℝ) ≤ (a t).re)
    (right : ∀ t, 0 < (z t).re)
    (turn : ∀ t, 0 < (a t * z t * exp (-(t:ℂ)*I)).re) :
    ∃ t, ‖a t‖^2 - ‖b t‖^2 ≤ 1/4 := by
  obtain ⟨t,ht⟩ := areaDrop a z ha hz left right turn
  exact ⟨t, by nlinarith [norm_nonneg (a t), sq_nonneg ‖b t‖]⟩

/-- The inverse map has leading modulus u and opposite modulus v. -/
theorem endpoint (r D u v : ℝ) (pos : 0 < D) (hr : 0 ≤ r)
    (inv : D * (u^2-v^2) = 1) (hu : 0 ≤ u) (test : r*u ≤ 1/2) :
    4*r^2 ≤ D := by
  have h : 4*(r*u)^2 ≤ 1 := by nlinarith [mul_nonneg hr hu]
  have hv : 0 ≤ D*v^2 := by positivity
  have h1 : 1 ≤ D*u^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h pos.le,
    mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]

theorem horizon (D : ℕ → ℝ) (m : ℕ) (r : ℝ)
    (start : D 0 ≤ 1) (step : ∀ i < m, D (i+1) ≤ D i / 4)
    (finish : 4*r^2 ≤ D m) : r ≤ (1/2:ℝ)^(m+1) := by
  have h : ∀ i ≤ m, D i ≤ ((1/2:ℝ)^i)^2 := by
    intro i
    induction i with
    | zero => simpa using fun _ : 0 ≤ m => start
    | succ i ih =>
      intro hi
      rw [pow_succ (1/2:ℝ) i]
      nlinarith [step i hi, ih (by omega)]
  rw [pow_succ]
  nlinarith [h m le_rfl, show 0 ≤ (1/2:ℝ)^m by positivity]

/-- The orientation-preserving postcomposition changes the leading
coefficient by a factor with positive real part after removing f. -/
theorem correction (f g a b : ℂ) (hf : ‖g‖ < ‖f‖) (ha : ‖b‖ < ‖a‖) :
    let z := 1 + (g * star b)/(f*a)
    0 < z.re ∧ f*a*z = f*a + g*star b := by
  have h : ‖g * star b‖ < ‖f*a‖ := by
    rw [norm_mul, norm_mul, norm_star]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hf.le ha (norm_nonneg _)
      ((norm_nonneg _).trans_lt hf)
  have pos := (norm_nonneg _).trans_lt h
  have small : ‖g * star b / (f*a)‖ < 1 := by
    rw [norm_div]
    exact (div_lt_one pos).mpr h
  constructor
  · rw [add_re, one_re]
    linarith [(abs_lt.mp ((abs_re_le_norm _).trans_lt small)).1]
  · rw [mul_add, mul_one, mul_div_cancel₀ _ (norm_pos_iff.mp pos)]

end DeepThought.PhaseArea
