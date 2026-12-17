import ModeCapture

namespace DeepThought.DiffusiveEcho
open Real ModeCapture
noncomputable section

def cost (k s t : ℝ) := k^2*t + k*s*t^2 + s^2*t^3/3
def amp (r ν k s t : ℝ) := r * exp (-ν*π^2*cost k s t)
def field (r ν k s t : ℝ) := wave (amp r ν k s t) (k+s*t)

theorem cost_rate (k s t : ℝ) : HasDerivAt (cost k s) ((k+s*t)^2) t := by
  have h := hasDerivAt_id' t
  convert (((h.const_mul (k^2)).add ((h.pow 2).const_mul (k*s))).add
    (((h.pow 3).const_mul (s^2)).div_const 3)) using 1 <;> first | rfl | ring

theorem amplitude_rate (r ν k s t : ℝ) :
    HasDerivAt (amp r ν k s) (-ν*((k+s*t)*π)^2*amp r ν k s t) t := by
  convert (((cost_rate k s t).const_mul (-ν*π^2)).exp.const_mul r) using 1
  · rfl
  unfold amp
  ring

theorem laplacian (r k x : ℝ) :
    deriv (deriv (fun y => (wave r k y).1)) x = -(k*π)^2*(wave r k x).1 ∧
    deriv (deriv (fun y => (wave r k y).2)) x = -(k*π)^2*(wave r k x).2 := by
  have h (z : ℝ) := (hasDerivAt_id' z).mul_const (k*π)
  simp only [wave,spin,mul_zero,sub_zero,add_zero]
  rw [show deriv (fun y => cos (y*(k*π))*r) = fun y => -sin (y*(k*π))*(k*π)*r by
        funext y; simp,
      show deriv (fun y => sin (y*(k*π))*r) = fun y => cos (y*(k*π))*(k*π)*r by
        funext y; simp]
  constructor
  · convert ((((h x).sin.neg).mul_const (k*π)).mul_const r).deriv using 1
    ring
  · rw [(((h x).cos.mul_const (k*π)).mul_const r).deriv]
    ring

theorem equation (r ν k s t x : ℝ) :
    let F := field r ν k s
    HasDerivAt (fun u => (F u x).1)
      (-s*π*x*(F t x).2 + ν*deriv (deriv (fun y => (F t y).1)) x) t ∧
    HasDerivAt (fun u => (F u x).2)
      (s*π*x*(F t x).1 + ν*deriv (deriv (fun y => (F t y).2)) x) t := by
  intro F
  unfold F field
  rw [(laplacian _ _ _).1,(laplacian _ _ _).2]
  have h := ((((hasDerivAt_id' t).const_mul s).const_add k).mul_const π).const_mul x
  simp only [wave,spin,mul_zero,sub_zero,add_zero]
  constructor
  · convert h.cos.mul (amplitude_rate r ν k s t) using 1; ring
  · convert h.sin.mul (amplitude_rate r ν k s t) using 1; ring

theorem balance (r ν k s t : ℝ) :
    HasDerivAt (fun u => energy (field r ν k s u))
      (-2*ν*gradSq (field r ν k s t) 0) t := by
  simp only [field,total,gradient]
  convert (amplitude_rate r ν k s t).pow 2 using 1; ring

def echo (r ν T : ℝ) := field (amp r ν 0 1 T) ν T (-1) T

theorem join (r ν T : ℝ) :
    field (amp r ν 0 1 T) ν T (-1) 0 = field r ν 0 1 T := by
  simp [field,amp,cost]

theorem returned (r ν T : ℝ) :
    echo r ν T = fun _ => (r*exp (-(2/3)*ν*π^2*T^3),0) := by
  funext x
  simp [echo,field,amp,cost,wave,spin,mul_assoc,← exp_add]
  ring_nf
  simp

theorem perfect (r T : ℝ) : echo r 0 T = fun _ => (r,0) := by
  simp [returned]

theorem scaled (r ν T c : ℝ) (hc : 0 < c) :
    echo r (ν/c^3) (c*T) = echo r ν T := by
  rw [returned,returned]
  have h : -(2/3)*(ν/c^3)*π^2*(c*T)^3 = -(2/3)*ν*π^2*T^3 := by field_simp
  rw [h]

theorem gradient_identity (r ν t x : ℝ) :
    ν^2 * gradSq (field r ν 0 1 t) x ^ 3 =
    r^6 * π^2 * ((ν*π^2*t^3)*exp (-(ν*π^2*t^3)))^2 := by
  rw [field,gradient,amp]
  have e : exp (-ν*π^2*cost 0 1 t)^3 = exp (-(ν*π^2*t^3)) := by
    rw [← Real.exp_nat_mul]
    norm_num [cost]
    ring_nf
  rw [← e]
  ring

theorem sharp_bound (r ν t x : ℝ) (hn : 0 ≤ ν) (ht : 0 ≤ t) :
    ν^2 * gradSq (field r ν 0 1 t) x ^ 3 ≤ r^6 * π^2 * exp (-1)^2 := by
  rw [gradient_identity]
  let y := ν*π^2*t^3
  have h : y * exp (-y) ≤ exp (-1) := by
    calc
      _ ≤ exp (y-1)*exp (-y) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        linarith [Real.add_one_le_exp (y-1)]
      _ = _ := by rw [← exp_add]; ring_nf
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold y; positivity) h 2)
    (by positivity)

theorem peak (r ν t x : ℝ) (h : ν*π^2*t^3 = 1) :
    ν^2 * gradSq (field r ν 0 1 t) x ^ 3 = r^6 * π^2 * exp (-1)^2 := by
  rw [gradient_identity,h,one_mul]

end
end DeepThought.DiffusiveEcho
