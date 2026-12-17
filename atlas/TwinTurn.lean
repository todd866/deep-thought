import TwinPolynomial

namespace DeepThought.TwinTurn
open Real TwinEscape TwinWindow TwinPolynomial
noncomputable section

theorem turn (s : Run) : ∃ T > 0, s.a T = 2*π := by
  have p := sqrt_pos.mpr (pos s)
  let H := 2*π / √(excess s)
  have hp : 0 < H := by unfold H; positivity
  have c : Continuous s.a := continuous_iff_continuousAt.mpr fun t => (s.da t).continuousAt
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope s.a s.v hp c.continuousOn (fun x _ => s.da x)
  rw [s.start,sub_zero,sub_zero,eq_div_iff hp.ne'] at h
  have z : √(excess s)*H = 2*π := by unfold H; field_simp
  have b : 2*π ≤ s.a H := by
    linarith [mul_le_mul_of_nonneg_right (speed_floor s u hu.1.le) hp.le]
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc hp.le c.continuousOn
    (show 2*π ∈ Set.Icc (s.a 0) (s.a H) from ⟨by rw [s.start]; positivity,b⟩)
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,e⟩
  intro h0
  rw [← h0,s.start] at e
  linarith [pi_pos]

theorem end_speed (s : Run) {T : ℝ} (p : 0 < T) (e : s.a T = 2*π) :
    s.v T = s.v 0 := by
  have h := conserved s T
  rw [e,cos_two_pi,excess] at h
  nlinarith [s.fast,speed_floor s T p.le,sqrt_nonneg (excess s)]

def reverseRun (s : Run) {T : ℝ} (p : 0 < T) (e : s.a T = 2*π) : Run where
  a t := 2*π-s.a (T-t)
  v t := s.v (T-t)
  da t := by
    convert ((s.da (T-t)).comp t ((hasDerivAt_id' t).const_sub T)).const_sub (2*π) using 1
    · rfl
    · ring
  dv t := by
    convert (s.dv (T-t)).comp t ((hasDerivAt_id' t).const_sub T) using 1
    · rfl
    · rw [sin_two_pi_sub,cos_two_pi_sub]
      ring
  start := by simp [e]
  fast := by simpa only [sub_zero,end_speed s p e] using s.fast

theorem reflect (s : Run) {T : ℝ} (p : 0 < T) (e : s.a T = 2*π) (u : ℝ) (hu : 0 ≤ u) :
    s.a (T-u) = 2*π-s.a u ∧ s.v (T-u) = s.v u := by
  let q := reverseRun s p e
  have h := track (pair q) (pair s) u hu
  have init : err (pair q) (pair s) 0 = 0 := by
    simp [err,pair,q,reverseRun,s.start,e,end_speed s p e]
  rw [init,mul_zero] at h
  simp only [err,pair,q,reverseRun] at h
  have a : (2*π-s.a (T-u)-s.a u)^2 ≤ 0 := by
    linarith [sq_nonneg (-(2*π-s.a (T-u))- -s.a u),sq_nonneg (s.v (T-u)-s.v u),
      sq_nonneg (-s.v (T-u)- -s.v u)]
  have v : (s.v (T-u)-s.v u)^2 ≤ 0 := by
    linarith [sq_nonneg (-(2*π-s.a (T-u))- -s.a u),sq_nonneg (2*π-s.a (T-u)-s.a u),
      sq_nonneg (-s.v (T-u)- -s.v u)]
  constructor <;> nlinarith

theorem half (s : Run) {T : ℝ} (p : 0 < T) (e : s.a T = 2*π) : s.a (T/2) = π := by
  have h := (reflect s p e (T/2) (by linarith)).1
  rw [show T-T/2 = T/2 by ring] at h
  linarith

theorem incoming (s : Run) {T : ℝ} (p : 0 < T) (e : s.a T = 2*π)
    (u : ℝ) (hu : 0 ≤ u) (h : u ≤ T/2) :
    (s.a u-angle u)^2 + (s.v u-speed u)^2 ≤ 5*excess s*(1+T)^2 := by
  have k := (increasing s hu (show 0 ≤ T/2 by linarith) h).trans (half s p e).le
  have z := pos s
  have b : (s.a u-angle u)^2 ≤ excess s*(1+T)^2 := by
    apply (before s u hu k).trans
    rw [sq,← mul_assoc]
    gcongr <;> linarith
  have d := correction s u hu
  have l : (s.v u-(1+cos (s.a u)))^2 ≤ excess s :=
    (sq_le_sq₀ d.1 (sqrt_nonneg _ ) |>.mpr d.2).trans (sq_sqrt z.le).le
  have j := sq_le_sq.mpr (abs_cos_sub_cos_le (s.a u) (angle u))
  have a : excess s ≤ excess s*(1+T)^2 :=
    le_mul_of_one_le_right z.le (by nlinarith)
  rw [(phase u hu).2.2]
  linarith only [a,b,l,j,sq_nonneg ((s.v u-(1+cos (s.a u)))-(cos (s.a u)-cos (angle u)))]

theorem outgoing (s : Run) {T : ℝ} (p : 0 < T) (e : s.a T = 2*π)
    (u : ℝ) (hu : 0 ≤ u) (h : u ≤ T/2) :
    (s.a (T-u)-(2*π-angle u))^2 + (s.v (T-u)-speed u)^2 ≤ 5*excess s*(1+T)^2 := by
  obtain ⟨a,v⟩ := reflect s p e u hu
  rw [a,v,show 2*π-s.a u-(2*π-angle u) = -(s.a u-angle u) by ring,neg_sq]
  exact incoming s p e u hu h

end
end DeepThought.TwinTurn
