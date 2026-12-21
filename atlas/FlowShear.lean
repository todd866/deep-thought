import FlowContrast
namespace DeepThought.FlowShear
open Real Finset DeepThought.FlowContrast
noncomputable section

/-- Velocity (V(y),0,0) on the periodic box. -/
def V (a b y : ℝ) := a * sin y + b * sin (2*y)

theorem smooth (a b : ℝ) (n : ℕ) : ContDiff ℝ n (V a b) := by
  unfold V; fun_prop

theorem advective (a b x y z : ℝ) :
    deriv (fun _ : ℝ => V a b y) x = 0 ∧
    V a b y * deriv (fun _ : ℝ => V a b y) x +
      0 * deriv (V a b) y + 0 * deriv (fun _ : ℝ => V a b y) z = 0 := by
  simp

/-- Longitudinal projection for displacement (2π/3,2π/3,2π/3). -/
def inc (a b y : ℝ) := (V a b (y+π/3) - V a b (y-π/3)) / √3

theorem increment (a b y : ℝ) : inc a b y = a*cos y + b*cos (2*y) := by
  have h : sin (2*(π/3)) = √3 / 2 := by
    rw [sin_two_mul,sin_pi_div_three,cos_pi_div_three]; ring
  unfold inc V
  rw [mul_add,mul_sub,sin_add,sin_sub,sin_add,sin_sub,h,sin_pi_div_three]
  field_simp
  ring

def phase (y : ℝ) : Fin 4 → ℝ := ![y, y+π, y+π/2, y-π/2]

theorem block (a b y : ℝ) :
    ∑ i, (inc a b (phase y i))^3 = 6*a^2*b*(cos (2*y))^2 := by
  simp [Fin.sum_univ_succ,phase,increment]
  rw [show 2*(y+π) = 2*y+2*π by ring,show 2*(y+π/2) = 2*y+π by ring,
      show 2*(y-π/2) = 2*y-π by ring]
  simp only [cos_add_two_pi,cos_add_pi,cos_sub_pi,cos_add_pi_div_two,cos_sub_pi_div_two]
  have e : cos (2*y) = cos y ^ 2 - sin y ^ 2 := by
    rw [cos_two_mul]; linarith [sin_sq_add_cos_sq y]
  rw [e]; ring

abbrev Index := Bool × Fin 4
def samples (a b y : ℝ) (i : Index) := inc a b (phase (if i.1 then y+π/4 else y) i.2)
def weights (_ : Index) := (1/8 : ℝ)

theorem normal : ∑ i, weights i = 1 := by norm_num [weights,Index]

theorem skew (a b y : ℝ) : moment weights (samples a b y) = 3*a^2*b/4 := by
  unfold moment weights samples
  rw [← mul_sum,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true,block]
  rw [show 2*(y+π/4) = 2*y+π/2 by ring,cos_add_pi_div_two]
  linear_combination (3*a^2*b/4) * sin_sq_add_cos_sq (2*y)

theorem bounded (a b y : ℝ) (i : Index) : |samples a b y i| ≤ |a|+|b| := by
  unfold samples; rw [increment]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))

theorem falsePositive (y : ℝ) :
    contrast (mass weights (samples 1 (-1) y) 2) = -(3/64) ∧
    contrast (mass weights (samples 1 1 y) 2) = 3/64 := by
  have h (b : ℝ) := signedMoment weights (samples 1 b y) (L:=2) (by norm_num) normal
  constructor
  · have v := h (-1); rw [skew] at v; linarith
  · have v := h 1; rw [skew] at v; linarith


def shear (ν b t y : ℝ) := V (exp (-ν*t)) (b * exp (-4*ν*t)) y

theorem diffusion (ν b t y : ℝ) :
    deriv (fun s => shear ν b s y) t = ν * deriv (deriv (shear ν b t)) y := by
  have ht := ((((hasDerivAt_id' t).const_mul (-ν)).exp).mul_const (sin y)).add
    (((((hasDerivAt_id' t).const_mul (-4*ν)).exp).const_mul b).mul_const (sin (2*y)))
  change HasDerivAt (fun s => shear ν b s y) _ t at ht
  have hy (v : ℝ) := ((hasDerivAt_sin v).const_mul (exp (-ν*t))).add
    ((((hasDerivAt_id' v).const_mul 2).sin).const_mul (b*exp (-4*ν*t)))
  have dy : deriv (shear ν b t) = fun v =>
      exp (-ν*t) * cos v + b*exp (-4*ν*t) * (cos (2*v) * (2*1)) := by
    funext v; exact (hy v).deriv
  have hyy := ((hasDerivAt_cos y).const_mul (exp (-ν*t))).add
    (((((hasDerivAt_id' y).const_mul 2).cos).mul_const (2*1)).const_mul (b*exp (-4*ν*t)))
  change HasDerivAt (fun v => exp (-ν*t) * cos v +
    b*exp (-4*ν*t) * (cos (2*v) * (2*1))) _ y at hyy
  rw [ht.deriv,dy,hyy.deriv]
  ring

theorem decay (ν b t y : ℝ) :
    contrast (mass weights (samples (exp (-ν*t)) (b*exp (-4*ν*t)) y) 2) =
      3*b*exp (-6*ν*t)/64 := by
  have h := signedMoment weights (samples (exp (-ν*t)) (b*exp (-4*ν*t)) y)
    (L:=2) (by norm_num) normal
  rw [skew] at h
  rw [show -6*ν*t = (-ν*t + -ν*t) + -4*ν*t by ring,exp_add,exp_add]
  linarith

/-- Reverse the streamwise component of the separation, leaving the
transverse separation fixed. Any parallel shear changes sign. -/
theorem mirror {A : Type} [Fintype A] (p u : A → ℝ) (one : ∑ i, p i = 1)
    {L : ℝ} (hl : 0 < L) :
    contrast (mass p u L) + contrast (mass p (fun i => -u i) L) = 0 := by
  have h : moment p (fun i => -u i) = -moment p u := by
    unfold moment; rw [← sum_neg_distrib]
    apply sum_congr rfl; intro i _; ring
  apply (mul_eq_zero.mp (show 2 * L^3 * (contrast (mass p u L) +
      contrast (mass p (fun i => -u i) L)) = 0 by
    rw [mul_add,signedMoment p u hl one,signedMoment p _ hl one,h,add_neg_cancel])).resolve_left
  positivity

theorem gradient (y : ℝ) : deriv (V 1 (-1)) y = cos y - 2*cos (2*y) := by
  have d := ((hasDerivAt_sin y).const_mul (1:ℝ)).add
    ((((hasDerivAt_id' y).const_mul 2).sin).const_mul (-1:ℝ))
  change HasDerivAt (V 1 (-1)) _ y at d
  rw [d.deriv]; ring

private theorem squareBlock (y : ℝ) :
    ∑ i, (deriv (V 1 (-1)) (phase y i))^2 = 2 + 16*(cos (2*y))^2 := by
  simp [Fin.sum_univ_succ,phase,gradient]
  rw [show 2*(y+π) = 2*y+2*π by ring,show 2*(y+π/2) = 2*y+π by ring,
      show 2*(y-π/2) = 2*y-π by ring]
  simp only [cos_add_two_pi,cos_add_pi,cos_sub_pi,cos_add_pi_div_two,cos_sub_pi_div_two]
  linear_combination 2 * sin_sq_add_cos_sq y

theorem meanSquare (y : ℝ) :
    (∑ i : Index, weights i *
      (deriv (V 1 (-1)) (phase (if i.1 then y+π/4 else y) i.2))^2) = 5/2 := by
  unfold weights
  rw [← mul_sum,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true,squareBlock]
  rw [show 2*(y+π/4) = 2*y+π/2 by ring,cos_add_pi_div_two]
  linear_combination 2 * sin_sq_add_cos_sq (2*y)

/-- Match the numerical four-fifths ratio at this one separation. -/
theorem matched (y : ℝ) {r : ℝ} (hr : 0 < r) :
    moment weights (samples 1 (-1) y) = -(4/5) * ((3/(8*r)) * (5/2)) * r := by
  rw [skew]
  field_simp
  ring

theorem evenPart (signal shearNoise : ℝ) :
    ((signal + shearNoise) + (signal - shearNoise)) / 2 = signal := by ring
end
end DeepThought.FlowShear
