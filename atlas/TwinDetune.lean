import TwinTurn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace DeepThought.TwinDetune
open Real
noncomputable section

def potential (K x : ℝ) := (1+cos x)^2+(1-2*K)*sin x^2

structure Orbit (K : ℝ) where
  a : ℝ → ℝ
  v : ℝ → ℝ
  da : ∀ t, HasDerivAt a (v t) t
  dv : ∀ t, HasDerivAt v (-sin (a t)-K*sin (2*a t)) t
  start : a 0 = 0

theorem conserved {K : ℝ} (s : Orbit K) (t : ℝ) :
    s.v t^2 = s.v 0^2-4+potential K (s.a t) := by
  let f := fun u => s.v u^2-potential K (s.a u)
  have d (u : ℝ) : HasDerivAt f 0 u := by
    have c := (((s.da u).cos).const_add 1).pow 2
    have z := (((s.da u).sin).pow 2).const_mul (1-2*K)
    convert ((s.dv u).pow 2).sub (c.add z) using 1
    · rfl
    · simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,sin_two_mul]
      ring
  have h := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) t 0
  unfold f at h
  rw [s.start,show potential K 0 = 4 by simp [potential]; norm_num] at h
  linarith

theorem complete_square (K x : ℝ) :
    2*K*potential K x = (1+2*K*cos x)^2-(2*K-1)^2 := by
  unfold potential
  rw [show sin x^2 = 1-cos x^2 by linarith [sin_sq_add_cos_sq x]]
  ring

theorem below {K : ℝ} (h : 2*K ≤ 1) (x : ℝ) :
    (1+cos x)^2 ≤ potential K x := by
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _))

theorem barrier {K : ℝ} (s : Orbit K) (hk : 1 < 2*K) (t : ℝ) (ht : 0 ≤ t)
    (reach : π ≤ s.a t) : (2*K-1)^2 ≤ 2*K*(s.v 0^2-4) := by
  have c : Continuous s.a := continuous_iff_continuousAt.mpr fun u => (s.da u).continuousAt
  let x := arccos (-1/(2*K))
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc ht c.continuousOn
    (show x ∈ Set.Icc (s.a 0) (s.a t) by
      rw [s.start]; exact ⟨arccos_nonneg _,(arccos_le_pi _).trans reach⟩)
  have p : 0 < 2*K := by linarith
  have z : 1+2*K*cos (s.a u) = 0 := by
    rw [hu,show cos x = -1/(2*K) from cos_arccos
      ((le_div_iff₀ p).mpr (by linarith)) ((div_le_iff₀ p).mpr (by linarith))]
    have k : 0 < K := by linarith
    field_simp
    ring
  have h := complete_square K (s.a u)
  rw [z] at h
  linarith [congrArg (fun y => 2*K*y) (conserved s u),mul_nonneg p.le (sq_nonneg (s.v u))]

theorem scaled (μ r y : ℝ) (hr : 0 < r) :
    (r^4*(1+(r*y)^2)^2 + 4*(r*y)^4 + 4*μ*(r*y)^2)/r^4 =
      (1+r^2*y^2)^2 + 4*y^4 + 4*(μ/r^2)*y^2 := by
  field_simp

def stretch (r t : ℝ) := sinh (r*t)/r

theorem below_orbit (r : ℝ) (hr : 0 < r) :
    ∃ s : Orbit ((1-r^2)/2), s.v 0 = 2 ∧ ∀ t, s.a t = 2*arctan (stretch r t) := by
  let u := stretch r
  let w := fun t => cosh (r*t)
  let a := fun t => 2*arctan (u t)
  let v := fun t => 2*w t/(1+(u t)^2)
  have du (t : ℝ) : HasDerivAt u (w t) t := by
    convert (((hasDerivAt_id' t).const_mul r).sinh.div_const r) using 1
    · rfl
    · unfold w
      field_simp
  have dw (t : ℝ) : HasDerivAt w (r^2*u t) t := by
    convert ((hasDerivAt_id' t).const_mul r).cosh using 1
    · unfold u stretch
      field_simp
  have da (t : ℝ) : HasDerivAt a (v t) t := by
    convert ((du t).arctan.const_mul 2) using 1
    · unfold v
      ring
  have dv (t : ℝ) : HasDerivAt v (-sin (a t)-(1-r^2)/2*sin (2*a t)) t := by
    have p : 0 < 1+(u t)^2 := by positivity
    have id : (w t)^2 = 1+r^2*(u t)^2 := by
      unfold w u stretch
      rw [div_pow, mul_div_cancel₀ _ (by positivity : r^2 ≠ 0)]
      linarith [cosh_sq_sub_sinh_sq (r*t)]
    have c : cos (a t) = 2/(1+(u t)^2)-1 := by
      unfold a
      rw [cos_two_mul,cos_arctan,div_pow,sq_sqrt p.le]
      ring
    convert ((dw t).const_mul 2).div (((du t).pow 2).const_add 1) p.ne' using 1
    · rw [sin_two_mul (a t),c,show sin (a t) = _ from PrimeCapture.half_sine (u t)]
      norm_num
      field_simp
      nlinarith only [congrArg (fun z => z*u t) id]
  exact ⟨⟨a,v,da,dv,by simp [a,u,stretch]⟩,by simp [v,u,w,stretch],fun _ => rfl⟩

end
end DeepThought.TwinDetune
