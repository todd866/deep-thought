import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination

namespace DeepThought.PendulumReadout
open Real
noncomputable section

def obs (a v : ℝ) := (cos a, -sin a*v)
def energy (a v : ℝ) := v^2/2 + 1 - cos a
def accel (a b K : ℝ) := -sin a + K*sin (b-a)
def curve (a v b K : ℝ) := -cos a*v^2 - sin a*accel a b K

theorem cubic (a v : ℝ) :
    (obs a v).2^2 = 2*(1-(obs a v).1^2)*(energy a v-1+(obs a v).1) := by
  simp only [obs,energy]
  linear_combination v^2 * sin_sq_add_cos_sq a

theorem hidden (a v : ℝ) : obs (-a) (-v) = obs a v := by simp [obs]

theorem curvature {a v : ℝ → ℝ} {t b K : ℝ}
    (ha : HasDerivAt a (v t) t) (hv : HasDerivAt v (accel (a t) b K) t) :
    HasDerivAt (fun s => (obs (a s) (v s)).2) (curve (a t) (v t) b K) t := by
  convert ha.sin.neg.mul hv using 1
  · rfl
  · simp only [curve, Pi.neg_apply]
    ring

theorem joint (a v b K : ℝ) : curve (-a) (-v) (-b) K = curve a v b K := by
  simp only [curve,accel,sin_sub,sin_neg,cos_neg]
  ring

theorem split (a v b K : ℝ) :
    curve a v b K - curve a v (-b) K = -2*K*sin a*cos a*sin b := by
  simp only [curve,accel,sin_sub,sin_neg,cos_neg]
  ring

theorem blind_iff (a v b K : ℝ) :
    curve a v b K = curve a v (-b) K ↔
      K = 0 ∨ sin a = 0 ∨ cos a = 0 ∨ sin b = 0 := by
  rw [← sub_eq_zero,split]
  simp [mul_eq_zero,or_assoc]

end
end DeepThought.PendulumReadout
