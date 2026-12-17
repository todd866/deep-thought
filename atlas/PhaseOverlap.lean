import FixedWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace DeepThought.PhaseOverlap
open Real
noncomputable section

/-- Time rescaled to [0,1]. The sign of a phase is chosen to make h positive. -/
structure Phase where
  q : ℝ → ℝ
  v : ℝ → ℝ
  h : ℝ
  pos : 0 < h
  zero : q 0 = 0
  rate : ∀ t, HasDerivAt q (v t) t
  near : ∀ t ∈ Set.Icc (0:ℝ) 1, 99/100*h ≤ v t ∧ v t ≤ 101/100*h

def Cert (s : Phase) (F : ℝ → ℝ) : Prop :=
  F 0 = 0 ∧ 51/100 ≤ F 1 ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,
    ∃ d, HasDerivAt F d t ∧ 0 ≤ d ∧ d ≤ 1 ∧
      d * (min 1 s.h)^2 ≤ 400*(sin (s.q t))^2

theorem travel (s : Phase) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    99/100*s.h*t ≤ s.q t ∧ s.q t ≤ 101/100*s.h*t := by
  rcases ht.1.eq_or_lt with e|p
  · rw [← e,s.zero]; simp
  have c : Continuous s.q := continuous_iff_continuousAt.mpr fun u => (s.rate u).continuousAt
  obtain ⟨u,hu,d⟩ := exists_hasDerivAt_eq_slope s.q s.v p c.continuousOn (fun x _ => s.rate x)
  have h := s.near u ⟨hu.1.le,hu.2.le.trans ht.2⟩
  rw [s.zero,sub_zero,sub_zero] at d
  rw [d,le_div_iff₀ p,div_le_iff₀ p] at h
  exact h

private def G (x : ℝ) := 11/16*x - sin x*cos x*(cos x^4/6+5/24*cos x^2+5/16)

private theorem gd (x : ℝ) : HasDerivAt G (1-cos x^6) x := by
  have c := hasDerivAt_cos x
  have a := ((((c.pow 4).div_const 6).add ((c.pow 2).const_mul (5/24))).add_const (5/16))
  convert ((hasDerivAt_id' x).const_mul (11/16)).sub (((hasDerivAt_sin x).mul c).mul a) using 1
  · rfl
  norm_num
  linear_combination -(5/16+5/8*cos x^2+5/6*cos x^4) * (sin_sq_add_cos_sq x)

theorem fast (s : Phase) (big : 9/4 ≤ s.h) :
    Cert s (fun t => G (s.q t)/(101/100*s.h)) := by
  have p := s.pos
  refine ⟨by simp [s.zero,G],?_,?_⟩
  · apply (le_div_iff₀ (by positivity)).mpr
    have z := (travel s (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)).1
    let x := s.q 1
    have a : sin x*cos x ≤ 1/2 := by nlinarith [sq_nonneg (sin x-cos x),sin_sq_add_cos_sq x]
    have b : cos x^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq x,sq_nonneg (sin x)]
    have e : cos x^4/6+5/24*cos x^2+5/16 ≤ 11/16 := by nlinarith [sq_le_sq₀ (sq_nonneg (cos x)) zero_le_one |>.mpr b]
    have w := mul_le_mul a e (by positivity) (by norm_num)
    change 51/100*(101/100*s.h) ≤ G x
    unfold G
    change 99/100*s.h*1 ≤ x at z
    linarith
  · intro t ht
    obtain ⟨l,u⟩ := s.near t ht
    have v : 0 ≤ s.v t := by linarith
    let x := s.q t
    have b : cos x^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq x,sq_nonneg (sin x)]
    have a : 0 ≤ 1-cos x^6 := by
      have w := pow_le_pow_left₀ (sq_nonneg (cos x)) b 3
      nlinarith
    have z : 1-cos x^6 ≤ 3*sin x^2 := by
      nlinarith [mul_nonneg (sq_nonneg (1-cos x^2)) (show 0 ≤ 2+cos x^2 by positivity),
        sin_sq_add_cos_sq x]
    refine ⟨_,((gd x).comp t (s.rate t)).div_const (101/100*s.h),?_,?_,?_⟩
    · exact div_nonneg (mul_nonneg a v) (by positivity)
    · apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (show 0 ≤ cos x^6 by positivity) v]
    · rw [min_eq_left (show 1 ≤ s.h by linarith),one_pow,mul_one,div_le_iff₀ (by positivity)]
      exact mul_le_mul (z.trans (by change 3*sin x^2 ≤ 400*sin x^2; nlinarith [sq_nonneg (sin x)])) u v (by positivity)

private theorem sine_low {x : ℝ} (p : 0 ≤ x) (u : x ≤ 23/10) : x/8 ≤ sin x := by
  have k : 1/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos]; linarith [pi_lt_four]
  rcases le_total x (π/2) with h|h
  · nlinarith [mul_le_sin p h]
  · have l : 0 ≤ π-x := by linarith [pi_gt_three]
    have e := mul_le_sin l (show π-x ≤ π/2 by linarith)
    rw [sin_pi_sub] at e
    nlinarith [mul_le_mul_of_nonneg_right k l,pi_gt_three]

theorem slow (s : Phase) (small : s.h ≤ 9/4) :
    Cert s (fun t => 4/3*t^3-t^4+1/5*t^5) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro t ht
  have d : HasDerivAt (fun y : ℝ => 4/3*y^3-y^4+1/5*y^5) ((2*t-t^2)^2) t := by
    have i := hasDerivAt_id' t
    convert (((i.pow 3).const_mul (4/3)).sub (i.pow 4)).add ((i.pow 5).const_mul (1/5)) using 1
    norm_num
    ring
  have p := s.pos
  obtain ⟨l,u⟩ := travel s ht
  obtain ⟨a,b⟩ := ht
  have z : 0 ≤ 2*t-t^2 := by nlinarith
  have m : 0 ≤ min 1 s.h := le_min zero_le_one p.le
  have r := sine_low (show 0 ≤ s.q t by nlinarith)
    (show s.q t ≤ 23/10 by nlinarith)
  have one : (2*t-t^2)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ z (show 2*t-t^2 ≤ 1 by nlinarith [sq_nonneg (1-t)]) 2
  refine ⟨_,d,sq_nonneg _,one,?_⟩
  have g : (2*t-t^2)*min 1 s.h ≤ 20*sin (s.q t) := by
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) s.h) z,
      mul_nonneg (sq_nonneg t) p.le]
  nlinarith [pow_le_pow_left₀ (mul_nonneg z m) g 2]

private theorem exists_cert (s : Phase) : ∃ F, Cert s F := by
  rcases le_total s.h (9/4) with h|h
  · exact ⟨_,slow s h⟩
  · exact ⟨_,fast s h⟩

theorem overlap (s r : Phase) :
    (min 1 s.h)^2*(min 1 r.h)^2 ≤
      8000000*(∫ t in (0:ℝ)..1, sin (s.q t)^2*sin (r.q t)^2) := by
  obtain ⟨F,fz,fo,df⟩ := exists_cert s
  obtain ⟨H,hz,ho,dh⟩ := exists_cert r
  let k := (min 1 s.h)^2*(min 1 r.h)^2
  have pk : 0 ≤ k := by unfold k; positivity
  let g := fun t => sin (s.q t)^2*sin (r.q t)^2
  have cs : Continuous s.q := continuous_iff_continuousAt.mpr fun t => (s.rate t).continuousAt
  have cr : Continuous r.q := continuous_iff_continuousAt.mpr fun t => (r.rate t).continuousAt
  have cg : Continuous g := by unfold g; fun_prop
  let W := fun t => 160000*(∫ x in (0:ℝ)..t, g x) - (F t+H t-t)*k
  have D (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ∃ d, HasDerivAt W d t ∧ 0 ≤ d := by
    obtain ⟨a,da,pa,ua,la⟩ := df t ht
    obtain ⟨b,db,pb,ub,lb⟩ := dh t ht
    have i := intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable 0 t)
      cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
    refine ⟨_,(i.const_mul 160000).sub (((da.add db).sub (hasDerivAt_id' t)).mul_const k),?_⟩
    have m := mul_le_mul la lb (by positivity) (by positivity)
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ua) (sub_nonneg.mpr ub)) pk
    unfold g k at *
    linarith only [m,h]
  have cw : ContinuousOn W (Set.Icc 0 1) := fun t ht =>
    (D t ht).choose_spec.1.continuousAt.continuousWithinAt
  obtain ⟨x,hx,q⟩ := exists_hasDerivAt_eq_slope W (deriv W) zero_lt_one cw
    (fun t ht => (D t ⟨ht.1.le,ht.2.le⟩).choose_spec.1.differentiableAt.hasDerivAt)
  obtain ⟨_,d,h⟩ := D x ⟨hx.1.le,hx.2.le⟩
  rw [← d.deriv,q,sub_zero,div_one] at h
  have a : W 0 = 0 := by simp [W,fz,hz]
  rw [a,sub_zero] at h
  unfold W at h
  change k ≤ 8000000*(∫ t in (0:ℝ)..1, g t)
  linarith [mul_le_mul_of_nonneg_right fo pk,mul_le_mul_of_nonneg_right ho pk]

end
end DeepThought.PhaseOverlap
