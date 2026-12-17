import PhaseOverlap
import Mathlib.Analysis.Complex.ExponentialBounds

namespace DeepThought.PhaseMotion
open Real PhaseOverlap
noncomputable section

structure Motion where
  q : ℝ → ℝ
  v : ℝ → ℝ
  a : ℝ → ℝ
  zero : q 0 = 0
  dq : ∀ x, HasDerivAt q (v x) x
  dv : ∀ x, HasDerivAt v (a x) x
  bound : ∀ x, |a x| ≤ 2*|q x|

private theorem mvt {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    {t : ℝ} (ht : 0 < t) :
    ∃ x ∈ Set.Ioo 0 t, f t-f 0 = d x*t := by
  have c : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope f d ht c.continuousOn (fun x _ => hd x)
  rw [sub_zero] at h
  exact ⟨x,hx,by rw [h,div_mul_cancel₀ _ ht.ne']⟩

theorem energy (s : Motion) {t : ℝ} (ht : 0 ≤ t) :
    s.v t^2+2*s.q t^2 ≤ exp (3*t)*s.v 0^2 := by
  rcases ht.eq_or_lt with e|p
  · simp [← e,s.zero]
  let f := fun x => (s.v x^2+2*s.q x^2)*exp (-(3*x))
  have D (x : ℝ) : ∃ d, HasDerivAt f d x ∧ d ≤ 0 := by
    have h := (((s.dv x).pow 2).add (((s.dq x).pow 2).const_mul 2)).mul
      ((hasDerivAt_id' x).const_mul 3).neg.exp
    refine ⟨_,h,?_⟩
    have a : s.a x^2 ≤ 4*s.q x^2 := by
      have b := pow_le_pow_left₀ (abs_nonneg _) (s.bound x) 2
      rw [sq_abs,mul_pow,sq_abs] at b
      linarith
    have g : 2*s.v x*s.a x+4*s.q x*s.v x ≤ 3*(s.v x^2+2*s.q x^2) := by
      nlinarith only [a,sq_nonneg (3*s.v x-2*s.a x),sq_nonneg (3*s.v x-4*s.q x)]
    norm_num
    linarith [mul_le_mul_of_nonneg_right g (exp_pos (-(3*x))).le]
  obtain ⟨x,_,e⟩ := mvt (fun x => (D x).choose_spec.1) p
  have h := mul_nonpos_of_nonpos_of_nonneg (D x).choose_spec.2 p.le
  rw [← e] at h
  simp only [f,s.zero,mul_zero,exp_zero,exp_neg,← div_eq_mul_inv] at h
  have u := (div_le_iff₀ (exp_pos (3*t))).mp (sub_nonpos.mp h)
  linarith

theorem near (s : Motion) {t : ℝ} (ht : 0 ≤ t) (u : t ≤ 1/32) :
    |s.v t-s.v 0| ≤ |s.v 0|/100 := by
  rcases ht.eq_or_lt with e|p
  · rw [← e,sub_self,abs_zero]; positivity
  obtain ⟨x,hx,e⟩ := mvt s.dv p
  obtain ⟨y,hy,d⟩ := mvt s.dq hx.1
  rw [s.zero,sub_zero] at d
  have l : exp (3*y) ≤ 3 := (exp_le_exp.mpr (show 3*y ≤ 1 by linarith [hy.2,hx.2])).trans
    exp_one_lt_three.le
  have r : |s.v y| ≤ 2*|s.v 0| := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,sq_abs]
    nlinarith [energy s hy.1.le,mul_le_mul_of_nonneg_right l (sq_nonneg (s.v 0))]
  rw [e,abs_mul,abs_of_pos p]
  apply le_trans (mul_le_mul_of_nonneg_right (s.bound x) p.le)
  rw [d,abs_mul,abs_of_pos hx.1]
  calc
    _ ≤ 2*(2*|s.v 0| *(1/32))*(1/32) := by
      have xp := hx.1.le
      have xu := hx.2.le.trans u
      gcongr
    _ ≤ _ := by linarith [abs_nonneg (s.v 0)]

theorem rescale (s : Motion) {L : ℝ} (hl : 0 < L) (hu : L ≤ 1/32)
    (nz : s.v 0 ≠ 0) :
    ∃ p : Phase, p.h = L*|s.v 0| ∧ ∀ x, sin (p.q x)^2 = sin (s.q (L*x))^2 := by
  let k : ℝ := if 0 < s.v 0 then 1 else -1
  have r (t : ℝ) : HasDerivAt (fun x => k*s.q (L*x)) (k*(s.v (L*t)*L)) t :=
    by simpa only [mul_one,Function.comp_def] using ((s.dq (L*t)).comp t ((hasDerivAt_id' t).const_mul L)).const_mul k
  have h (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      99/100*(L*|s.v 0|) ≤ k*(s.v (L*x)*L) ∧ k*(s.v (L*x)*L) ≤ 101/100*(L*|s.v 0|) := by
    have a := abs_le.mp (near s (mul_nonneg hl.le hx.1)
      ((mul_le_of_le_one_right hl.le hx.2).trans hu))
    have b := mul_le_mul_of_nonneg_right a.1 hl.le
    have c := mul_le_mul_of_nonneg_right a.2 hl.le
    rcases nz.lt_or_gt with l|l
    · simp only [k,ite_eq_right l.not_gt,abs_of_neg l] at *
      constructor <;> linarith
    · simp only [k,ite_eq_left l,abs_of_pos l] at *
      constructor <;> linarith
  refine ⟨⟨_,_,L*|s.v 0|,by positivity,?_,r,h⟩,rfl,?_⟩
  · simp [s.zero]
  · intro x
    change sin (k*s.q (L*x))^2 = _
    unfold k
    split <;> simp

def factor (L T : ℝ) := exp (3*T)*(T/L)^2

theorem upper (s : Motion) {L x T : ℝ} (hl : 0 < L) (lt : L ≤ T)
    (hx : 0 ≤ x) (xt : x ≤ T) :
    sin (s.q x)^2 ≤ factor L T * (min 1 (L*|s.v 0|))^2 := by
  have tp := hl.trans_le lt
  have pf : 1 ≤ factor L T := by
    have h : 1 ≤ T/L := (one_le_div hl).mpr lt
    exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by positivity)) (one_le_pow₀ h)
  rcases le_total 1 (L*|s.v 0|) with h|h
  · rw [min_eq_left h,one_pow,mul_one]
    exact (show sin (s.q x)^2 ≤ 1 by nlinarith [sin_sq_add_cos_sq (s.q x),sq_nonneg (cos (s.q x))]).trans pf
  rw [min_eq_right h]
  rcases hx.eq_or_lt with z|p
  · rw [← z,s.zero,sin_zero]; unfold factor; norm_num; positivity
  obtain ⟨t,ht,e⟩ := mvt s.dq p
  rw [s.zero,sub_zero] at e
  have u : s.v t^2 ≤ exp (3*T)*s.v 0^2 := by
    have a := exp_le_exp.mpr (show 3*t ≤ 3*T by linarith [ht.2])
    nlinarith [energy s ht.1.le,mul_le_mul_of_nonneg_right a (sq_nonneg (s.v 0))]
  calc
    _ ≤ s.q x^2 := Real.sin_sq_le_sq
    _ = s.v t^2*x^2 := by rw [e,mul_pow]
    _ ≤ exp (3*T)*s.v 0^2*T^2 := by gcongr
    _ = _ := by unfold factor; rw [mul_pow,sq_abs]; field_simp

def K (L T : ℝ) := factor L T ^ 2 * 8000000 * L⁻¹

theorem joint (s r : Motion) {L x T : ℝ} (hl : 0 < L) (hu : L ≤ 1/32) (lt : L ≤ T)
    (hx : 0 ≤ x) (xt : x ≤ T) :
    sin (s.q x)^2*sin (r.q x)^2 ≤
      K L T*(∫ t in (0:ℝ)..T, sin (s.q t)^2*sin (r.q t)^2) := by
  let g := fun t => sin (s.q t)^2*sin (r.q t)^2
  have cs : Continuous s.q := continuous_iff_continuousAt.mpr fun t => (s.dq t).continuousAt
  have cr : Continuous r.q := continuous_iff_continuousAt.mpr fun t => (r.dq t).continuousAt
  have cg : Continuous g := by unfold g; fun_prop
  have nn : 0 ≤ ∫ t in (0:ℝ)..T, g t :=
    intervalIntegral.integral_nonneg (hl.le.trans lt) (fun t _ => by unfold g; positivity)
  have e : (min 1 (L*|s.v 0|))^2*(min 1 (L*|r.v 0|))^2 ≤
      8000000 * (L⁻¹ * ∫ t in (0:ℝ)..T, g t) := by
    by_cases a : s.v 0 = 0
    · simp [a]; positivity
    by_cases b : r.v 0 = 0
    · simp [b]; positivity
    obtain ⟨u,eu,fu⟩ := rescale s hl hu a
    obtain ⟨v,ev,fv⟩ := rescale r hl hu b
    have h := overlap u v
    simp_rw [eu,ev,fu,fv] at h
    change _ ≤ 8000000*(∫ t in (0:ℝ)..1, g (L*t)) at h
    rw [intervalIntegral.integral_comp_mul_left g hl.ne',mul_zero,mul_one,smul_eq_mul] at h
    have m := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume) (f := g)
      (show (0:ℝ) ≤ 0 from le_rfl) hl.le lt (Filter.Eventually.of_forall fun t => by
        change 0 ≤ g t
        unfold g
        positivity) (cg.intervalIntegrable 0 T)
    exact h.trans (by gcongr)
  have p : 0 ≤ factor L T := by unfold factor; positivity
  have j := mul_le_mul (upper s hl lt hx xt) (upper r hl lt hx xt) (by positivity) (by positivity)
  change _ ≤ K L T*(∫ t in (0:ℝ)..T, g t)
  unfold K
  linarith only [j,mul_le_mul_of_nonneg_left e (sq_nonneg (factor L T))]


open PopulationGain PopulationBudget FixedWindow
variable {n : ℕ}

/-- Linear comparison for any finite positive horizon. No energy-level hypothesis. -/
theorem population (s : Flow n) (hn : 0 < n) (start : C (s.a 0) = 2)
    {x T : ℝ} (pt : 0 < T) (hx : 0 ≤ x) (xt : x ≤ T) :
    spread s x ≤ K (min T (1/32)) T * (∫ t in (0:ℝ)..T, spread s t) := by
  have c0 (i : Fin n) : cos (s.a 0 i) = 1 := by
    have h := moment hn (s.a 0)
    have v : (cos (s.a 0 i)-(C (s.a 0)-1))^2 ≤ variance (s.a 0) :=
      Finset.single_le_sum (f := fun j => (cos (s.a 0 j)-(C (s.a 0)-1))^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have p : 0 ≤ ∑ j, (-sin (s.a 0 j))^2 := by positivity
    rw [start] at h v
    nlinarith
  let a := fun t i => s.a t i - s.a 0 i
  have sinA (t : ℝ) (i : Fin n) : sin (s.a t i) = sin (a t i) := by
    have z : sin (s.a 0 i) = 0 := by nlinarith [sin_sq_add_cos_sq (s.a 0 i),c0 i]
    simp [a,sin_sub,c0,z]
  have cosA (t : ℝ) (i : Fin n) : cos (s.a t i) = cos (a t i) := by
    have z : sin (s.a 0 i) = 0 := by nlinarith [sin_sq_add_cos_sq (s.a 0 i),c0 i]
    simp [a,cos_sub,c0,z]
  apply transfer hn
  intro i j
  have h (t : ℝ) := halves (a t i) (a t j) (C (s.a t))
    (range_gain hn _).1 (range_gain hn _).2
  have dv (t : ℝ) (k : Fin n) : HasDerivAt (fun u => s.v u k)
      (-C (s.a t)*sin (a t k)) t := by rw [← sinA]; exact s.dv t k
  have da (t : ℝ) (k : Fin n) : HasDerivAt (fun u => a u k) (s.v t k) t :=
    (s.da t k).sub_const _
  let u : Motion := {
    q := fun t => (a t i+a t j)/2
    v := fun t => (s.v t i+s.v t j)/2
    a := fun t => (-C (s.a t)*sin (a t i) + -C (s.a t)*sin (a t j))/2
    zero := by simp [a]
    dq := fun t => ((da t i).add (da t j)).div_const 2
    dv := fun t => ((dv t i).add (dv t j)).div_const 2
    bound := fun t => (h t).2.1.trans (mul_le_mul_of_nonneg_left abs_sin_le_abs (by norm_num)) }
  let w : Motion := {
    q := fun t => (a t i-a t j)/2
    v := fun t => (s.v t i-s.v t j)/2
    a := fun t => (-C (s.a t)*sin (a t i) - -C (s.a t)*sin (a t j))/2
    zero := by simp [a]
    dq := fun t => ((da t i).sub (da t j)).div_const 2
    dv := fun t => ((dv t i).sub (dv t j)).div_const 2
    bound := fun t => (h t).2.2.trans (mul_le_mul_of_nonneg_left abs_sin_le_abs (by norm_num)) }
  have e (t : ℝ) : (cos (s.a t i)-cos (s.a t j))^2 = 4*(sin (u.q t)^2*sin (w.q t)^2) := by
    rw [cosA t i,cosA t j,(h t).1]
    dsimp only [u,w]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  have b := joint u w (lt_min pt (by norm_num : (0:ℝ) < 1/32))
    (min_le_right _ _) (min_le_left _ _) hx xt
  linarith only [b]

theorem observation (s : Flow n) (hn : 0 < n) (start : C (s.a 0) = 2)
    (init : P (s.v 0) = n*C (s.a 0)^2) {x T y e : ℝ}
    (pt : 0 < T) (hx : 0 ≤ x) (xt : x ≤ T) (obs : |C (s.a T)-y| ≤ e) :
    spread s x ≤ K (min T (1/32)) T *
      (if T < 1/2 then budget T (y+e) else (1+T^2-2/(y+e))/T) := by
  apply (population s hn start pt hx xt).trans
  have l : 0 < min T (1/32) := lt_min pt (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by unfold K; positivity)
  split
  · exact noisy s hn init start pt.le obs
  · exact long_window s hn init start (by linarith) obs

end
end DeepThought.PhaseMotion
