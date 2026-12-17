import PopulationBudget
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace DeepThought.PopulationPeak
open Real Finset PopulationGain PopulationBudget
noncomputable section
variable {n : ℕ}

private theorem estimate (hn : 0 < n) (a v : Fin n → ℝ)
    (energy : P v = n*C a^2) (d r : ℝ) (hr : r^2 = variance a/n) :
    (∑ i, 2*(cos (a i)-(C a-1))*(-sin (a i)*v i-d))/n*r ≤ 4*(variance a/n) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have z : ∑ i, (cos (a i)-(C a-1)) = 0 := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold C
    field_simp
    ring
  have h := sum_le_sum (s := univ) (fun (i : Fin n) _ => show
      2*(cos (a i)-(C a-1))*(-sin (a i)*v i-d)*r ≤
      2*(cos (a i)-(C a-1))^2 + (v i)^2*(r^2/2) - (cos (a i)-(C a-1))*(2*d*r) by
    nlinarith only [sq_nonneg (2*(cos (a i)-(C a-1))+sin (a i)*v i*r),
      mul_nonneg (sq_nonneg (cos (a i))) (sq_nonneg (v i*r)),
      congrArg (fun y => y*(v i*r)^2) (sin_sq_add_cos_sq (a i))])
  rw [← sum_mul,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,← sum_mul,z] at h
  have m : (∑ i, (v i)^2) ≤ n*4 := by
    change P v ≤ _
    rw [energy]
    exact mul_le_mul_of_nonneg_left (by nlinarith [(range_gain hn a).1,
      (range_gain hn a).2]) p.le
  have q : r^2*n = variance a := by rw [hr,div_mul_cancel₀ _ p.ne']
  rw [div_mul_eq_mul_div, div_le_iff₀ p]
  unfold variance at *
  field_simp
  simp only [neg_mul] at h
  linarith [mul_le_mul_of_nonneg_right m (sq_nonneg r)]

theorem growth (s : Flow n) (hn : 0 < n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (x : ℝ) :
    ∃ d, HasDerivAt (fun t => (spread s t)^(3/2:ℝ)) d x ∧ d ≤ 6*spread s x := by
  have energy : P (s.v x) = n*C (s.a x)^2 := by linarith [invariant hn s x]
  have a := HasDerivAt.fun_sum (u := univ)
    (A := fun i t => (cos (s.a t i)-(C (s.a t)-1))^2)
    (fun i _ => ((s.da x i).cos.sub ((gain_rate s x).sub_const 1)).pow 2)
  have b := (a.div_const (n:ℝ)).rpow_const (p := (3/2:ℝ)) (Or.inr (by norm_num))
  refine ⟨_,b,?_⟩
  have hv : 0 ≤ spread s x := by unfold spread variance; positivity
  have e := estimate hn (s.a x) (s.v x) energy (J (s.a x) (s.v x)/n)
    (√(spread s x)) (sq_sqrt hv)
  rw [show (3/2:ℝ)-1 = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  norm_num [spread,variance] at e ⊢
  linarith

theorem excursion (s : Flow n) (hn : 0 < n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (start : C (s.a 0) = 2)
    {x T : ℝ} (hx : 0 ≤ x) (ht : x ≤ T) :
    (spread s x)^(3/2:ℝ) ≤ 6*(∫ u in (0:ℝ)..T, spread s u) := by
  have ca (i : Fin n) : Continuous (fun t => s.a t i) :=
    continuous_iff_continuousAt.mpr fun t => (s.da t i).continuousAt
  have cv : Continuous (spread s) := by unfold spread variance C; fun_prop
  have z : spread s 0 = 0 := by
    have h := moment hn (s.a 0)
    rw [start] at h
    have p : 0 ≤ ∑ i, (-sin (s.a 0 i))^2 := by positivity
    have v : 0 ≤ variance (s.a 0) := by unfold variance; positivity
    unfold spread
    rw [show variance (s.a 0) = 0 by linarith,zero_div]
  have m := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume) (f := spread s) (show (0:ℝ) ≤ 0 from le_rfl)
    hx ht (Filter.Eventually.of_forall (fun t => by
      change 0 ≤ spread s t
      unfold spread variance
      positivity)) (cv.intervalIntegrable 0 T)
  apply le_trans _ (mul_le_mul_of_nonneg_left m (by norm_num : (0:ℝ) ≤ 6))
  rcases hx.eq_or_lt with rfl|lt
  · simp [z,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
  let f := fun t => 6*(∫ u in (0:ℝ)..t, spread s u) - (spread s t)^(3/2:ℝ)
  have D (t : ℝ) : ∃ d, HasDerivAt f d t ∧ 0 ≤ d := by
    obtain ⟨b,hb,h⟩ := growth s hn init t
    have i := intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable 0 t)
      cv.stronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
    exact ⟨_,(i.const_mul 6).sub hb,sub_nonneg.mpr h⟩
  have c : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    (D t).choose_spec.1.continuousAt
  obtain ⟨t,_,dt⟩ := exists_hasDerivAt_eq_slope f (deriv f) lt c.continuousOn
    (fun t _ => (D t).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨_,hd,h⟩ := D t
  rw [← hd.deriv,dt] at h
  have q := (le_div_iff₀ (sub_pos.mpr lt)).mp h
  have h0 : f 0 = 0 := by simp [f,z,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
  rw [h0,zero_mul,sub_zero] at q
  exact sub_nonneg.mp q

theorem noisy_peak (s : Flow n) (hn : 0 < n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (start : C (s.a 0) = 2)
    {x T y e : ℝ} (hx : 0 ≤ x) (ht : x ≤ T) (obs : |C (s.a T)-y| ≤ e) :
    (spread s x)^(3/2:ℝ) ≤ 6*(if T < 1/2 then budget T (y+e)
      else (1+T^2-2/(y+e))/T) := by
  apply (excursion s hn init start hx ht).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  split
  · exact noisy s hn init start (hx.trans ht) obs
  · exact long_window s hn init start (by linarith) obs

end
end DeepThought.PopulationPeak
