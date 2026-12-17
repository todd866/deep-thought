import BrokenPair
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace DeepThought.CellDrift
open Real BrokenPair
noncomputable section

def mean (f : ℝ → ℝ) := (∫ x in (0:ℝ)..2*π, f x) / (2*π)

theorem average (f : ℝ → ℝ) (b : ℝ) (hc : Continuous f)
    (per : Function.Periodic f (2*π))
    (key : ∀ t, f t + f (t+π) + (f (t+π/2) + f (t+(π/2+π))) = 4*b) :
    mean f = b := by
  have move (d : ℝ) : (∫ t in (0:ℝ)..2*π, f (t+d)) = ∫ t in (0:ℝ)..2*π, f t := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add,add_comm (2*π)] using per.intervalIntegral_add_eq d 0
  have eq := congrArg (fun q : ℝ → ℝ => ∫ t in (0:ℝ)..2*π, q t) (funext key)
  simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_add, move, intervalIntegral.integral_const, smul_eq_mul,sub_zero] at eq
  unfold mean
  apply (div_eq_iff (by positivity : 2*π ≠ 0)).mpr
  linarith

def poly (e f g x X y Y z Z : ℝ) :=
  stretchAt (-f*y-g*Y*Z) (f*(1+e)*Z+g*y*z) (f*X+g*z*x) (-f*z-g*Z*X) (-f*x) (f*Y)

theorem form (e ν t x y z : ℝ) : stretch e ν t x y z =
    poly e (1-ν*t) (t*e) (sin x) (cos x) (sin y) (cos y) (sin z) (cos z) := by
  simp (disch := fun_prop) [stretch,ShearStretch.dx,ShearStretch.dy,ShearStretch.dz,X,Y,Z,poly]
  congr 1 <;> ring

def mx (e f g y Y z Z : ℝ) :=
  (1/2)*Z*Z*f*f*g + (1/2)*Z*Z*e*f*f*g + (1/2)*Z*f*g*g*y*z + (-1)*Z*f*f*f*y*z + (-1)*Y*Z*Z*f*f*g*z + (-1)*Z*e*f*f*f*y*z + (-1)*Y*Z*Z*e*f*f*g*z + (-1)*f*f*g*y*y*z*z + (-1)*Y*Z*f*g*g*y*z*z + (1/2)*Y*f*f*g*z + (-1/2)*f*f*g*z*z + (1)*Y*Z*f*f*f*y + (1)*Y*Z*e*f*f*f*y + (1)*Y*f*f*g*y*y*z + (1)*Y*Y*Z*Z*f*f*g + (1)*Y*Y*Z*Z*e*f*f*g + (1)*Y*Y*Z*f*g*g*y*z

set_option maxHeartbeats 3000000 in
theorem avg_x (e f g y Y z Z : ℝ) :
    mean (fun t => poly e f g (sin t) (cos t) y Y z Z) = mx e f g y Y z Z := by
  apply average
  · unfold poly stretchAt
    fun_prop
  · intro t
    simp
  · intro t
    rw [← add_assoc t (π/2) π]
    simp only [sin_add_pi,cos_add_pi,sin_add_pi_div_two,cos_add_pi_div_two,neg_neg]
    have alg (x X : ℝ) (h : x^2+X^2 = 1) :
        poly e f g x X y Y z Z + poly e f g (-x) (-X) y Y z Z +
        (poly e f g X (-x) y Y z Z + poly e f g (-X) x y Y z Z) = 4*mx e f g y Y z Z := by
      unfold poly mx stretchAt
      linear_combination ((2)*Z*Z*f*f*g + (2)*Z*Z*e*f*f*g + (2)*Z*f*g*g*y*z + (2)*Y*f*f*g*z + (-2)*f*f*g*z*z) * h
    exact alg _ _ (sin_sq_add_cos_sq t)

def my (e f g z Z : ℝ) :=
  (1)*Z*Z*f*f*g + (1)*Z*Z*e*f*f*g + (-1)*f*f*g*z*z

set_option maxHeartbeats 3000000 in
theorem avg_y (e f g z Z : ℝ) :
    mean (fun t => mx e f g (sin t) (cos t) z Z) = my e f g z Z := by
  apply average
  · unfold mx
    fun_prop
  · intro t
    simp
  · intro t
    rw [← add_assoc t (π/2) π]
    simp only [sin_add_pi,cos_add_pi,sin_add_pi_div_two,cos_add_pi_div_two,neg_neg]
    have alg (y Y : ℝ) (h : y^2+Y^2 = 1) :
        mx e f g y Y z Z + mx e f g (-y) (-Y) z Z +
        (mx e f g Y (-y) z Z + mx e f g (-Y) y z Z) = 4*my e f g z Z := by
      unfold mx my
      linear_combination ((-2)*f*f*g*z*z + (2)*Z*Z*f*f*g + (2)*Z*Z*e*f*f*g) * h
    exact alg _ _ (sin_sq_add_cos_sq t)

def mz (e f g : ℝ) :=
  (1/2)*e*f*f*g

set_option maxHeartbeats 3000000 in
theorem avg_z (e f g : ℝ) :
    mean (fun t => my e f g (sin t) (cos t) ) = mz e f g := by
  apply average
  · unfold my
    fun_prop
  · intro t
    simp
  · intro t
    rw [← add_assoc t (π/2) π]
    simp only [sin_add_pi,cos_add_pi,sin_add_pi_div_two,cos_add_pi_div_two,neg_neg]
    have alg (z Z : ℝ) (h : z^2+Z^2 = 1) :
        my e f g z Z  + my e f g (-z) (-Z)  +
        (my e f g Z (-z)  + my e f g (-Z) z ) = 4*mz e f g := by
      unfold my mz
      linear_combination ((2)*e*f*f*g) * h
    exact alg _ _ (sin_sq_add_cos_sq t)

def cell (e ν t : ℝ) := mean fun z => mean fun y => mean fun x => stretch e ν t x y z

theorem cell_mean (e ν t : ℝ) : cell e ν t = e^2/2*t*(1-ν*t)^2 := by
  unfold cell
  simp_rw [form,avg_x,avg_y,avg_z]
  unfold mz
  ring

theorem initial_drift (e ν : ℝ) : HasDerivAt (cell e ν) (e^2/2) 0 := by
  simp_rw [show cell e ν = fun t => e^2/2*t*(1-ν*t)^2 from funext (cell_mean e ν)]
  have h := hasDerivAt_id' (0:ℝ)
  convert (h.const_mul (e^2/2)).mul (((h.const_mul ν).const_sub 1).pow 2) using 1
  simp

end
end DeepThought.CellDrift
