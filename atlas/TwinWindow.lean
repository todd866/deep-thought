import TwinGap
import PrimeCapture

namespace DeepThought.TwinWindow
open Real TwinGap PendulumReadout
noncomputable section

structure Motion where
  a : ℝ → ℝ
  b : ℝ → ℝ
  v : ℝ → ℝ
  w : ℝ → ℝ
  da : ∀ t, HasDerivAt a (v t) t
  db : ∀ t, HasDerivAt b (w t) t
  dv : ∀ t, HasDerivAt v (accel (a t) (b t) (1/2)) t
  dw : ∀ t, HasDerivAt w (accel (b t) (a t) (1/2)) t

def angle (t : ℝ) := 2*arctan t
def speed (t : ℝ) := 2/(1+t^2)

theorem orbit (t : ℝ) :
    HasDerivAt angle (speed t) t ∧
    HasDerivAt speed (accel (angle t) (-angle t) (1/2)) t := by
  have p : 0 < 1+t^2 := by positivity
  constructor
  · convert (hasDerivAt_arctan t).const_mul 2 using 1
    · rfl
    unfold speed
    ring
  · have d := (hasDerivAt_const t (2:ℝ)).div (((hasDerivAt_id' t).pow 2).const_add 1) p.ne'
    have c : cos (angle t) = 2/(1+t^2)-1 := by
      rw [angle,cos_two_mul,cos_arctan,div_pow,Real.sq_sqrt p.le]
      ring
    convert d using 1
    · rfl
    unfold accel
    rw [sin_sub,cos_neg,sin_neg,c,show sin (angle t) = _ from PrimeCapture.half_sine t]
    norm_num
    field_simp
    ring

def ref : Motion where
  a := angle
  b := fun t => -angle t
  v := speed
  w := fun t => -speed t
  da t := (orbit t).1
  db t := (orbit t).1.neg
  dv t := (orbit t).2
  dw t := by
    convert (orbit t).2.neg using 1
    simp only [accel,sin_sub,sin_neg,cos_neg]
    ring

def distance (m : Motion) (t : ℝ) :=
  chord (m.a t) (m.b t)^2 + (m.v t-m.w t)^2

theorem exact_gap (t : ℝ) : distance ref t = 16/(1+t^2) := by
  simp only [distance,ref,chord,sub_neg_eq_add,show (angle t+angle t)/2 = angle t by ring,
    speed]
  rw [angle,PrimeCapture.half_sine]
  have p : 0 < 1+t^2 := by positivity
  field_simp
  ring

def err (m s : Motion) (t : ℝ) :=
  (m.a t-s.a t)^2 + (m.b t-s.b t)^2 + (m.v t-s.v t)^2 + (m.w t-s.w t)^2

theorem rate (a b v w A B V W : ℝ) :
    2*(a-A)*(v-V)+2*(b-B)*(w-W) +
    2*(v-V)*(accel a b (1/2)-accel A B (1/2)) +
    2*(w-W)*(accel b a (1/2)-accel B A (1/2)) ≤
    3*((a-A)^2+(b-B)^2+(v-V)^2+(w-W)^2) := by
  have lip (x y : ℝ) : (sin x-sin y)^2 ≤ (x-y)^2 :=
    sq_le_sq.mpr (abs_sin_sub_sin_le x y)
  unfold accel
  rw [show sin (a-b) = -sin (b-a) by rw [← sin_neg,neg_sub],
      show sin (A-B) = -sin (B-A) by rw [← sin_neg,neg_sub]]
  linarith only [lip a A,lip b B,lip (b-a) (B-A),
    sq_nonneg (a-A-(v-V)),sq_nonneg (b-B-(w-W)),
    sq_nonneg (v-V+(sin a-sin A)),sq_nonneg (w-W+(sin b-sin B)),
    sq_nonneg (v-V-(w-W)-(sin (b-a)-sin (B-A))),
    sq_nonneg (a-A+(b-B)),sq_nonneg (v-V+(w-W))]

theorem track (m s : Motion) (t : ℝ) (ht : 0 ≤ t) :
    err m s t ≤ exp (3*t)*err m s 0 := by
  let f := fun x => exp (-(3*x))*err m s x
  have step (x : ℝ) : ∃ d, HasDerivAt f d x ∧ d ≤ 0 := by
    have e : HasDerivAt (fun y => exp (-(3*y))) (exp (-(3*x))*(-3)) x := by
      simpa using! ((hasDerivAt_id' x).const_mul 3).neg.exp
    have g := ((((m.da x).sub (s.da x)).pow 2).add
      (((m.db x).sub (s.db x)).pow 2)).add (((m.dv x).sub (s.dv x)).pow 2)
    have d := e.mul (g.add (((m.dw x).sub (s.dw x)).pow 2))
    refine ⟨_,d,?_⟩
    simp only [Pi.add_apply,Pi.pow_apply,Pi.sub_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    linarith only [mul_le_mul_of_nonneg_left
      (rate (m.a x) (m.b x) (m.v x) (m.w x) (s.a x) (s.b x) (s.v x) (s.w x))
      (exp_pos (-(3*x))).le]
  have mono : Antitone f := by
    apply antitone_of_deriv_nonpos
    · intro x
      obtain ⟨_,d,_⟩ := step x
      exact d.differentiableAt
    · intro x
      obtain ⟨_,d,p⟩ := step x
      rwa [d.deriv]
  have h := mono ht
  simp only [f,mul_zero,inv_one,exp_zero,one_mul,exp_neg] at h
  exact (inv_mul_le_iff₀ (exp_pos _)).mp h

theorem compare (m s : Motion) (t : ℝ) :
    distance m t ≤ 2*distance s t + 4*err m s t := by
  have h := sq_le_sq.mpr (abs_sin_sub_sin_le ((m.a t-m.b t)/2) ((s.a t-s.b t)/2))
  unfold distance err chord
  linarith only [h,sq_nonneg (m.a t-s.a t+(m.b t-s.b t)),
    sq_nonneg (m.v t-s.v t+(m.w t-s.w t)),
    sq_nonneg (m.v t-m.w t-2*(s.v t-s.w t)),
    sq_nonneg (sin ((m.a t-m.b t)/2) - 2*sin ((s.a t-s.b t)/2))]

theorem window (m : Motion) (T H E : ℝ) (hT : 0 ≤ T) (small : E ≤ 4)
    (late : 32/(1+T^2) ≤ E/2)
    (near : err m ref 0 ≤ E/(8*exp (3*H))) (span : T ≤ H) :
    E < distance m 0 ∧ ∀ t ∈ Set.Icc T H, distance m t ≤ E := by
  have h0 : 0 ≤ err m ref 0 := by unfold err; positivity
  have h := (le_div_iff₀ (by positivity : 0 < 8*exp (3*H))).mp near
  constructor
  · have q := compare ref m 0
    rw [exact_gap,show err ref m 0 = err m ref 0 by unfold err; ring] at q
    norm_num at q
    have p : 1 ≤ exp (3*H) := one_le_exp_iff.mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left p h0]
  · rintro t ⟨lo,hi⟩
    have g := compare m ref t
    rw [exact_gap] at g
    have e := track m ref t (hT.trans lo)
    have p : exp (3*t) ≤ exp (3*H) := exp_le_exp.mpr (by linarith)
    have d : 32/(1+t^2) ≤ 32/(1+T^2) := by gcongr
    rw [show 2*(16/(1+t^2)) = 32/(1+t^2) by ring] at g
    linarith [mul_le_mul_of_nonneg_right p h0]

end
end DeepThought.TwinWindow
