import PrimeCapture

namespace DeepThought.CaptureLift
open Real Filter PrimeCapture
open scoped Topology
noncomputable section

structure Orbit (k S : ℝ) where
  q : ℝ → ℝ
  p : ℝ → ℝ
  dq : ∀ t, HasDerivAt q ((k*q t-p t)/(2*S)) t
  dp : ∀ t, HasDerivAt p ((q t-k*p t)/(2*S)) t

variable {k S : ℝ}

def phase (x : Orbit k S) (t : ℝ) := 2*arctan (x.p t / x.q t)

theorem projected (x : Orbit k S) (hs : 0 < S) (t : ℝ) (h : x.q t ≠ 0) :
    HasDerivAt (phase x) (1/S - k/S*sin (phase x t)) t := by
  have e := (((x.dp t).div (x.dq t) h).arctan).const_mul 2
  convert e using 1
  · rfl
  rw [phase,half_sine]
  simp only [Pi.div_apply]
  have z : 0 < 1+(x.p t/x.q t)^2 := by positivity
  field_simp
  ring

def reverse (x : Orbit k S) : Orbit k S where
  q := fun t => x.p (-t)
  p := fun t => x.q (-t)
  dq := by
    intro t
    convert (x.dp (-t)).comp t (hasDerivAt_id' t).neg using 1
    · rfl
    ring
  dp := by
    intro t
    convert (x.dq (-t)).comp t (hasDerivAt_id' t).neg using 1
    · rfl
    ring

theorem involution (x : Orbit k S) : reverse (reverse x) = x := by
  cases x
  simp [reverse]

theorem area (x y : Orbit k S) (t : ℝ) :
    HasDerivAt (fun s => x.q s*y.p s - x.p s*y.q s) 0 t := by
  convert ((x.dq t).mul (y.dp t)).sub ((x.dp t).mul (y.dq t)) using 1
  ring

theorem conserved (x y : Orbit k S) (t u : ℝ) :
    x.q t*y.p t - x.p t*y.q t = x.q u*y.p u - x.p u*y.q u := by
  exact is_const_of_deriv_eq_zero (fun t => (area x y t).differentiableAt)
    (fun t => (area x y t).deriv) t u

def factor (v t : ℝ) := exp (v*t/2)

theorem derivative (v t : ℝ) :
    HasDerivAt (factor v) (v/2 * factor v t) t := by
  convert (((hasDerivAt_id' t).const_mul v).div_const 2).exp using 1
  · rfl
  unfold factor
  ring

def lift (a b r S : ℝ) (ab : a*b = 1) (hs : 0 < S) :
    Orbit ((a+b)/2) S where
  q := fun t => factor ((b-a)/(2*S)) t + r*factor (-((b-a)/(2*S))) t
  p := fun t => a*factor ((b-a)/(2*S)) t + b*r*factor (-((b-a)/(2*S))) t
  dq := by
    intro t
    convert (derivative ((b-a)/(2*S)) t).add
      ((derivative (-((b-a)/(2*S))) t).const_mul r) using 1
    field_simp
    ring
  dp := by
    intro t
    convert ((derivative ((b-a)/(2*S)) t).const_mul a).add
      ((derivative (-((b-a)/(2*S))) t).const_mul (b*r)) using 1
    field_simp
    linear_combination -2*(factor ((b-a)/(2*S)) t + r*factor (-((b-a)/(2*S))) t)*ab

theorem ratio (a b r S : ℝ) (ab : a*b = 1) (hs : 0 < S) :
    phase (lift a b r S ab hs) = angle a b r ((b-a)/(2*S)) := by
  funext t
  let v := (b-a)/(2*S)
  have h : weight r v t = r*factor (-v) t / factor v t := by
    unfold weight factor
    rw [mul_div_assoc,← Real.exp_sub]
    congr 2
    ring
  change 2*arctan ((a*factor v t + b*r*factor (-v) t) /
    (factor v t + r*factor (-v) t)) = 2*arctan (blend a b (weight r v t))
  rw [h]
  unfold blend
  have hn : 0 < factor v t := exp_pos _
  congr 2
  rw [show a + b*(r*factor (-v) t/factor v t) =
    (a*factor v t+b*r*factor (-v) t)/factor v t by field_simp,
    show 1+r*factor (-v) t/factor v t =
    (factor v t+r*factor (-v) t)/factor v t by field_simp]
  exact (div_div_div_cancel_right₀ hn.ne' _ _).symm

theorem settling (a b r S : ℝ) (ab : a*b = 1) (hs : 0 < S) (hr : 0 < r) (lt : a < b) :
    let x := lift a b r S ab hs
    StrictAnti (phase x) ∧ Tendsto (phase x) atTop (𝓝 (2*arctan a)) ∧
    Tendsto x.q atTop atTop := by
  dsimp only
  rw [ratio]
  let v := (b-a)/(2*S)
  have hv : 0 < v := div_pos (by linarith) (by positivity)
  refine ⟨(approaching a b r v lt hr hv).1,PrimeCapture.limit a b r v hv,?_⟩
  have g : Tendsto (factor v) atTop atTop := by
    have h : Tendsto (fun t : ℝ => v*t/2) atTop atTop :=
      (tendsto_id.const_mul_atTop hv).atTop_div_const (by norm_num)
    exact tendsto_exp_atTop.comp h
  apply tendsto_atTop_mono _ g
  intro t
  exact le_add_of_nonneg_right (mul_nonneg hr.le (exp_pos _).le)

theorem separation (x y : Orbit k S) (t : ℝ) (hx : x.q t ≠ 0) (hy : y.q t ≠ 0) :
    (y.p t/y.q t - x.p t/x.q t)*(x.q t*y.q t) =
      x.q 0*y.p 0 - x.p 0*y.q 0 := by
  rw [← conserved x y t 0]
  field_simp

theorem finite_range (x y : Orbit k S) (t B : ℝ)
    (hx : 0 < x.q t) (hy : 0 < y.q t) (bx : x.q t ≤ B) (by' : y.q t ≤ B) :
    |x.q 0*y.p 0 - x.p 0*y.q 0| ≤ |y.p t/y.q t - x.p t/x.q t| * B^2 := by
  rw [← separation x y t hx.ne' hy.ne',abs_mul,abs_of_pos (mul_pos hx hy),sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul bx by' hy.le (hx.le.trans bx)) (abs_nonneg _)

end
end DeepThought.CaptureLift
