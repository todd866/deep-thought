import ShearStretch

namespace DeepThought.PeriodicStretch
open Real ShearStretch
noncomputable section

def d (ν t : ℝ) := exp (-ν*t)
def a (x y : ℝ) := sin y + cos x
def u (ν : ℝ) : Scalar := fun t _ y z => d ν t * a y z
def v (ν : ℝ) : Scalar := fun t x _ z => d ν t * a z x
def w (ν : ℝ) : Scalar := fun t x y _ => d ν t * a x y
def pressure (ν : ℝ) : Scalar := fun t x y z =>
  -(d ν t)^2 * (sin z*cos y + sin x*cos z + sin y*cos x)

def adv (ν : ℝ) (f : Scalar) : Scalar := fun t x y z =>
  u ν t x y z * dx f t x y z + v ν t x y z * dy f t x y z + w ν t x y z * dz f t x y z

def residualP (ν : ℝ) (f p : Scalar) : Scalar := fun t x y z =>
  dt f t x y z + adv ν f t x y z + p t x y z -
    ν*(dx (dx f) t x y z + dy (dy f) t x y z + dz (dz f) t x y z)

theorem spatial (ν t x y z : ℝ) :
    dx (u ν) t x y z + dy (v ν) t x y z + dz (w ν) t x y z = 0 ∧
    dy (w ν) t x y z - dz (v ν) t x y z = u ν t x y z ∧
    dz (u ν) t x y z - dx (w ν) t x y z = v ν t x y z ∧
    dx (v ν) t x y z - dy (u ν) t x y z = w ν t x y z := by
  simp [dx,dy,dz,u,v,w,a]
  constructor <;> [ring; constructor <;> ring]

theorem momentum (ν t x y z : ℝ) :
    residualP ν (u ν) (dx (pressure ν)) t x y z = 0 ∧
    residualP ν (v ν) (dy (pressure ν)) t x y z = 0 ∧
    residualP ν (w ν) (dz (pressure ν)) t x y z = 0 := by
  have h : deriv (fun x => exp (-(ν*x))) t = exp (-(ν*t)) * (-ν) := by
    simpa using! (((hasDerivAt_id' t).const_mul ν).neg.exp).deriv
  simp [residualP,adv,dx,dy,dz,dt,u,v,w,a,pressure,d,h]
  exact ⟨by ring,by ring,by ring⟩

def trilinear (x y z A B C : ℝ) :=
  A*(B*cos x-C*sin x) + B*(C*cos y-A*sin y) + C*(A*cos z-B*sin z)

def prodRate (ν : ℝ) : Scalar := fun t x y z =>
  u ν t x y z * adv ν (u ν) t x y z +
  v ν t x y z * adv ν (v ν) t x y z +
  w ν t x y z * adv ν (w ν) t x y z

theorem production (ν t x y z : ℝ) : prodRate ν t x y z =
    d ν t ^ 3 * trilinear x y z (a y z) (a z x) (a x y) := by
  simp [prodRate,adv,dx,dy,dz,u,v,w,a,trilinear]
  ring

theorem periodic (ν t x y z : ℝ) (i j k : ℤ) :
    let X := x+i*(2*π)
    let Y := y+j*(2*π)
    let Z := z+k*(2*π)
    (u ν t X Y Z,v ν t X Y Z,w ν t X Y Z,pressure ν t X Y Z) =
    (u ν t x y z,v ν t x y z,w ν t x y z,pressure ν t x y z) := by
  simp [u,v,w,a,pressure,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi]

def defect (x A B C : ℝ) := (B-√2*A*cos x)^2 + (C+√2*A*sin x)^2

theorem bound (x y z A B C : ℝ) :
    trilinear x y z A B C ≤ √2*(A^2+B^2+C^2) := by
  have h (q i j k : ℝ) : 2*√2*i*(j*cos q-k*sin q) ≤ 2*i^2+j^2+k^2 := by
    have e : 2*i^2+j^2+k^2 - 2*√2*i*(j*cos q-k*sin q) = defect q i j k := by
      unfold defect
      rw [sub_sq,add_sq,mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
      linear_combination -2*i^2 * Real.sin_sq_add_cos_sq q
    have p : 0 ≤ defect q i j k := by unfold defect; positivity
    linarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*√2)
  unfold trilinear
  have e : 2*√2*(√2*(A^2+B^2+C^2)) = 4*(A^2+B^2+C^2) := by
    rw [← mul_assoc, mul_assoc 2,← sq,Real.sq_sqrt (by norm_num)]
    ring
  rw [e]
  linarith [h x A B C,h y B C A,h z C A B]

theorem opposite (ν t x y z : ℝ) :
    prodRate ν t (x+π) (y+π) (z+π) = -prodRate ν t x y z := by
  rw [production,production]
  simp [a,trilinear]
  ring

def density (ν : ℝ) : Scalar := fun t x y z =>
  ((u ν t x y z)^2 + (v ν t x y z)^2 + (w ν t x y z)^2)/2

theorem material (ν t x y z : ℝ) :
    dt (density ν) t x y z + adv ν (density ν) t x y z =
    prodRate ν t x y z - 2*ν*density ν t x y z := by
  have h : deriv (fun x => exp (-(ν*x))) t = exp (-(ν*t)) * (-ν) := by
    simpa using! (((hasDerivAt_id' t).const_mul ν).neg.exp).deriv
  simp (disch := fun_prop) [density,adv,prodRate,dx,dy,dz,dt,u,v,w,a,d,h,deriv_div_const,deriv_fun_add,deriv_fun_pow',Finset.sum_range_succ]
  ring

theorem ceiling (ν t x y z : ℝ) :
    prodRate ν t x y z ≤ 2*√2*d ν t*density ν t x y z := by
  rw [production]
  apply le_trans (mul_le_mul_of_nonneg_left (bound x y z (a y z) (a z x) (a x y))
    (show 0 ≤ d ν t ^ 3 by unfold d; positivity))
  unfold density u v w
  exact le_of_eq (by ring)

theorem diagonal (ν x : ℝ) :
    dt (density ν) 0 x x x + adv ν (density ν) 0 x x x =
      3*(a x x)^2*(cos x-sin x-ν) := by
  rw [material,production]
  simp [density,u,v,w,d,trilinear]
  ring

theorem threshold (ν : ℝ) (hn : 0 ≤ ν) :
    (∀ t x y z : ℝ, 0 ≤ t →
      dt (density ν) t x y z + adv ν (density ν) t x y z ≤ 0) ↔ √2 ≤ ν := by
  constructor
  · intro h
    by_contra! lt
    let c := (ν+√2)/(2*√2)
    have hc : 0 < c := by unfold c; positivity
    have cu : c < 1 := (div_lt_iff₀ (by positivity : 0 < 2*√2)).mpr (by linarith)
    let x := arccos c - π/4
    have r : cos x - sin x = √2*c := by
      unfold x
      rw [cos_sub,sin_sub,cos_pi_div_four,sin_pi_div_four,cos_arccos (by linarith) cu.le]
      ring
    have e : √2*c = (ν+√2)/2 := by unfold c; field_simp
    have pos : 0 < (a x x)^2 := by
      unfold a
      have sqr : (cos x-sin x)^2 < (√2)^2 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
      rw [Real.sq_sqrt (by norm_num)] at sqr
      nlinarith [sin_sq_add_cos_sq x]
    have q := h 0 x x x le_rfl
    rw [diagonal] at q
    exact (not_lt.mpr q) (mul_pos (by positivity) (by linarith))
  · intro h t x y z ht
    rw [material,sub_nonpos]
    have hd : d ν t ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have g : 0 ≤ density ν t x y z := by unfold density; positivity
    exact (ceiling ν t x y z).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [Real.sqrt_nonneg 2]) g)

theorem smooth (ν : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun p : ℝ × ℝ × ℝ × ℝ =>
      (u ν p.1 p.2.1 p.2.2.1 p.2.2.2, v ν p.1 p.2.1 p.2.2.1 p.2.2.2,
        w ν p.1 p.2.1 p.2.2.1 p.2.2.2,pressure ν p.1 p.2.1 p.2.2.1 p.2.2.2)) := by
  unfold u v w a pressure d
  fun_prop

theorem cell (ν t : ℝ) :
    MeasureTheory.IntegrableOn (fun p : ℝ × ℝ × ℝ => density ν t p.1 p.2.1 p.2.2)
      (Set.Icc (0,0,0) (2*π,2*π,2*π)) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply Continuous.continuousOn
  unfold density u v w a
  fun_prop

theorem positive (ν t : ℝ) : prodRate ν t 0 0 0 = 3*d ν t^3 := by
  rw [production]
  norm_num [a,trilinear]
  ring

end
end DeepThought.PeriodicStretch
