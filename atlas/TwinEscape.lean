import TwinWindow

namespace DeepThought.TwinEscape
open Real TwinWindow PendulumReadout
noncomputable section

structure Run where
  a : ℝ → ℝ
  v : ℝ → ℝ
  da : ∀ t, HasDerivAt a (v t) t
  dv : ∀ t, HasDerivAt v (-sin (a t)*(1+cos (a t))) t
  start : a 0 = 0
  fast : 2 < v 0

theorem identity (x : ℝ) : accel x (-x) (1/2) = -sin x*(1+cos x) := by
  simp only [accel,sin_sub,sin_neg,cos_neg]
  ring

def pair (s : Run) : Motion where
  a := s.a
  b t := -s.a t
  v := s.v
  w t := -s.v t
  da := s.da
  db t := (s.da t).neg
  dv t := by rw [identity]; exact s.dv t
  dw t := by
    convert (s.dv t).neg using 1
    simp only [accel,sin_sub,sin_neg,cos_neg]
    ring

def excess (s : Run) := (s.v 0)^2-4

theorem conserved (s : Run) (t : ℝ) :
    (s.v t)^2-(1+cos (s.a t))^2 = excess s := by
  let f := fun u => (s.v u)^2-(1+cos (s.a u))^2
  have d (u : ℝ) : HasDerivAt f 0 u := by
    convert ((s.dv u).pow 2).sub ((((s.da u).cos).const_add 1).pow 2) using 1
    · norm_num
      ring
  have h := is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
    (fun u => (d u).deriv) t 0
  unfold f at h
  rw [s.start,cos_zero] at h
  unfold excess
  linarith

theorem separation (s : Run) (t : ℝ) :
    distance (pair s) t = 8*(1+cos (s.a t))+4*excess s := by
  simp only [distance,pair,TwinGap.chord,sub_neg_eq_add,
    show (s.a t+s.a t)/2 = s.a t by ring]
  linarith [conserved s t,sin_sq_add_cos_sq (s.a t)]

theorem speed_floor (s : Run) (t : ℝ) (ht : 0 ≤ t) : √(excess s) ≤ s.v t := by
  have pos : 0 < excess s := by unfold excess; nlinarith [s.fast]
  have p : 0 ≤ s.v t := by
    by_contra! neg
    have c : Continuous s.v := continuous_iff_continuousAt.mpr fun u => (s.dv u).continuousAt
    obtain ⟨u,_,h⟩ := intermediate_value_Icc' ht c.continuousOn
      (show (0:ℝ) ∈ Set.Icc (s.v t) (s.v 0) from ⟨neg.le,by linarith [s.fast]⟩)
    have g := conserved s u
    rw [h] at g
    nlinarith [sq_nonneg (1+cos (s.a u))]
  exact (Real.sqrt_le_iff).mpr ⟨p,by linarith [conserved s t,sq_nonneg (1+cos (s.a t))]⟩

theorem returns (s : Run) (H : ℝ) (hH : 0 ≤ H) :
    ∃ t > H, distance (pair s) t = 16+4*excess s := by
  have p : 0 < √(excess s) := Real.sqrt_pos.mpr (by unfold excess; nlinarith [s.fast])
  have c : Continuous s.a := continuous_iff_continuousAt.mpr fun u => (s.da u).continuousAt
  obtain ⟨n,hn⟩ := exists_nat_gt (s.a H/(2*π))
  have hi := (div_lt_iff₀ (by positivity : 0 < 2*π)).mp hn
  let d := (n*(2*π)-s.a H)/√(excess s)
  have hd : 0 < d := div_pos (by linarith) p
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope s.a s.v
    (show H < H+d by linarith) c.continuousOn (fun x _ => s.da x)
  rw [add_sub_cancel_left,eq_div_iff hd.ne'] at h
  have k : √(excess s)*d = n*(2*π)-s.a H := by unfold d; field_simp
  have b : n*(2*π) ≤ s.a (H+d) := by
    linarith [mul_le_mul_of_nonneg_right (speed_floor s u (hH.trans hu.1.le)) hd.le]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (show H ≤ H+d by linarith) c.continuousOn
    (show (n:ℝ)*(2*π) ∈ Set.Icc (s.a H) (s.a (H+d)) from ⟨hi.le,b⟩)
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,?_⟩
  · intro ht'
    subst t
    exact hi.ne eq
  · rw [separation,eq,cos_nat_mul_two_pi]
    ring

theorem same_record (s : Run) (t : ℝ) :
    obs ((pair s).a t) ((pair s).v t) = obs ((pair s).b t) ((pair s).w t) :=
  (hidden (s.a t) (s.v t)).symm

theorem temporary (s : Run) (T H E : ℝ) (hT : 0 ≤ T) (small : E ≤ 4)
    (late : 32/(1+T^2) ≤ E/2)
    (near : 2*(s.v 0-2)^2 ≤ E/(8*exp (3*H))) (span : T ≤ H) :
    E < distance (pair s) 0 ∧
    (∀ t ∈ Set.Icc T H, distance (pair s) t ≤ E) ∧
    ∀ L ≥ H, ∃ t > L, 16 < distance (pair s) t := by
  have gap0 : err (pair s) ref 0 = 2*(s.v 0-2)^2 := by
    simp [err,pair,ref,angle,speed,s.start]
    ring
  obtain ⟨p,q⟩ := window (pair s) T H E hT small late (gap0.le.trans near) span
  refine ⟨p,q,?_⟩
  intro L hl
  obtain ⟨t,ht,h⟩ := returns s L ((hT.trans span).trans hl)
  refine ⟨t,ht,?_⟩
  rw [h]
  unfold excess
  nlinarith [s.fast]

end
end DeepThought.TwinEscape
