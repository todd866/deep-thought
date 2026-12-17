import DiffusiveEcho

namespace DeepThought.ShearStretch
open Real
noncomputable section

abbrev Scalar := ℝ → ℝ → ℝ → ℝ → ℝ
def dx (f : Scalar) : Scalar := fun t x y z => deriv (fun u => f t u y z) x
def dy (f : Scalar) : Scalar := fun t x y z => deriv (fun u => f t x u z) y
def dz (f : Scalar) : Scalar := fun t x y z => deriv (fun u => f t x y u) z
def dt (f : Scalar) : Scalar := fun t x y z => deriv (fun u => f u x y z) t
def amp (ν t : ℝ) := exp (-ν*(t+t^3/3))
def U : Scalar := fun _ _ _ _ => 0
def V : Scalar := fun _ x _ _ => -x
def W (ν : ℝ) : Scalar := fun t x y _ => amp ν t * cos (y+t*x)

def residual (ν : ℝ) (f : Scalar) : Scalar := fun t x y z =>
  dt f t x y z + U t x y z * dx f t x y z + V t x y z * dy f t x y z +
    W ν t x y z * dz f t x y z -
    ν * (dx (dx f) t x y z + dy (dy f) t x y z + dz (dz f) t x y z)

theorem rate (ν t : ℝ) : HasDerivAt (amp ν) (-ν*(1+t^2)*amp ν t) t := by
  have h := hasDerivAt_id' t
  convert ((h.add ((h.pow 3).div_const 3)).const_mul (-ν)).exp using 1
  · rfl
  unfold amp
  simp only [Pi.add_apply,Pi.pow_apply]
  ring

theorem wx (ν : ℝ) : dx (W ν) = fun t x y _ => -amp ν t*sin (y+t*x)*t := by
  funext t x y z
  unfold dx W
  rw [((((hasDerivAt_id' x).const_mul t).const_add y).cos.const_mul (amp ν t)).deriv]
  ring

theorem wy (ν : ℝ) : dy (W ν) = fun t x y _ => -amp ν t*sin (y+t*x) := by
  funext t x y z
  unfold dy W
  rw [(((hasDerivAt_id' y).add_const (t*x)).cos.const_mul (amp ν t)).deriv]
  ring

theorem wxx (ν t x y z : ℝ) : dx (dx (W ν)) t x y z = -t^2*W ν t x y z := by
  rw [wx]
  unfold dx W
  rw [(((((hasDerivAt_id' x).const_mul t).const_add y).sin.const_mul (-amp ν t)).mul_const t).deriv]
  ring

theorem wyy (ν t x y z : ℝ) : dy (dy (W ν)) t x y z = -W ν t x y z := by
  rw [wy]
  unfold dy W
  rw [(((hasDerivAt_id' y).add_const (t*x)).sin.const_mul (-amp ν t)).deriv]
  ring

theorem momentum (ν t x y z : ℝ) :
    residual ν U t x y z = 0 ∧ residual ν V t x y z = 0 ∧ residual ν (W ν) t x y z = 0 := by
  refine ⟨by simp [residual,U,dx,dy,dz,dt],by simp [residual,V,U,dx,dy,dz,dt],?_⟩
  unfold residual
  rw [wxx,wyy,wy]
  simp only [U,V,dt,dz,W,deriv_const]
  have h := (rate ν t).mul (((hasDerivAt_id' t).mul_const x).const_add y).cos
  change HasDerivAt (fun u => amp ν u * cos (y + u*x)) _ t at h
  rw [h.deriv]
  ring

theorem divergence (ν t x y z : ℝ) : dx U t x y z + dy V t x y z + dz (W ν) t x y z = 0 := by
  simp [dx,dy,dz,U,V,W]

def stretch (ν : ℝ) : Scalar := fun t x y z =>
  let a := dy (W ν) t x y z - dz V t x y z
  let b := dz U t x y z - dx (W ν) t x y z
  let c := dx V t x y z - dy U t x y z
  let along := fun f => a*dx f t x y z + b*dy f t x y z + c*dz f t x y z
  a*along U + b*along V + c*along (W ν)

theorem production (ν t x y z : ℝ) :
    stretch ν t x y z = t*(amp ν t*sin (y+t*x))^2 := by
  unfold stretch; dsimp only
  rw [wx,wy]
  simp [U,V,dx,dy,dz,W]
  ring

theorem active (ν t : ℝ) (ht : 0 < t) : 0 < stretch ν t 0 (π/2) 0 := by
  rw [production]
  simp only [mul_zero,add_zero,Real.sin_pi_div_two,amp]
  positivity

def enstrophy (ν : ℝ) : Scalar := fun t x y z =>
  ((dy (W ν) t x y z - dz V t x y z)^2 + (dz U t x y z - dx (W ν) t x y z)^2 +
    (dx V t x y z - dy U t x y z)^2)/2

theorem streamline (ν t x y z : ℝ) :
    enstrophy ν t x (y-t*x) z = (1 + (1+t^2)*(amp ν t*sin y)^2)/2 := by
  unfold enstrophy
  rw [wx,wy]
  simp [U,V,dx,dy,dz]
  ring

def growth (ν t : ℝ) := t - ν*(1+t^2)^2

theorem material (ν t x y z : ℝ) :
    HasDerivAt (fun u => enstrophy ν u x (y-u*x) z)
      (growth ν t * (amp ν t*sin y)^2) t := by
  simp_rw [streamline]
  have h := (((((hasDerivAt_id' t).pow 2).const_add 1).mul
    (((rate ν t).mul_const (sin y)).pow 2)).const_add 1).div_const 2
  convert h using 1; simp only [Pi.pow_apply,growth]; ring

def critical : ℝ := 3*√3/16

theorem factor (t : ℝ) :
    -16*growth critical t = (√3*t-1)^2*(√3*t^2+2*t+3*√3) := by
  unfold growth critical
  linear_combination (-√3*t^4 - 3*√3*t^2 + 6*t) *
    Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)

theorem threshold (ν : ℝ) :
    (∀ t : ℝ, 0 ≤ t → growth ν t ≤ 0) ↔ critical ≤ ν := by
  constructor
  · intro h
    have eq : √3*(√3/3)-1 = 0 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    have e := factor (√3/3)
    rw [eq] at e
    have g := h (√3/3) (by positivity)
    by_contra! lt
    unfold growth at g e
    nlinarith [mul_pos (sub_pos.mpr lt) (show 0 < (1+(√3/3)^2)^2 by positivity)]
  · intro h t ht
    have e := factor t
    have p : 0 ≤ (√3*t-1)^2*(√3*t^2+2*t+3*√3) := by positivity
    unfold growth at e ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (1+t^2))]

theorem smooth (ν : ℝ) (n : ℕ) :
    ContDiff ℝ n (fun p : ℝ × ℝ × ℝ × ℝ =>
      (U p.1 p.2.1 p.2.2.1 p.2.2.2, V p.1 p.2.1 p.2.2.1 p.2.2.2,
        W ν p.1 p.2.1 p.2.2.1 p.2.2.2)) := by
  unfold U V W amp
  fun_prop

theorem no_growth (ν : ℝ) :
    (∀ t x y z : ℝ, 0 ≤ t →
      deriv (fun u => enstrophy ν u x (y-u*x) z) t ≤ 0) ↔ critical ≤ ν := by
  rw [← threshold]
  constructor
  · intro h t ht
    have e := h t 0 (π/2) 0 ht
    rw [(material ν t 0 (π/2) 0).deriv,Real.sin_pi_div_two,mul_one] at e
    exact nonpos_of_mul_nonpos_left e (by unfold amp; positivity)
  · intro h t x y z ht
    rw [(material ν t x y z).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (h t ht) (sq_nonneg _)

end
end DeepThought.ShearStretch
