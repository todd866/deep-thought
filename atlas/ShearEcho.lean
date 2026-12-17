import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

namespace DeepThought.ShearEcho
open Real
noncomputable section

def wave (a v t x : ℝ) := a * cos (x + (1-t)*v)

theorem transport (a v t x : ℝ) :
    deriv (fun s => wave a v s x) t + v * deriv (wave a v t) x = 0 := by
  have ht := (((((hasDerivAt_id' t).const_sub 1).mul_const v).const_add x).cos).const_mul a
  have hx := (((hasDerivAt_id' x).add_const ((1-t)*v)).cos).const_mul a
  change HasDerivAt (fun s => wave a v s x) _ t at ht
  change HasDerivAt (wave a v t) _ x at hx
  rw [ht.deriv,hx.deriv]
  ring

def reading (V : ℝ → ℝ) (t x : ℝ) :=
  (∫ y in (0:ℝ)..π, wave (deriv V y) (V y) t x) / (2*π)

variable (V : ℝ → ℝ) (smooth : ContDiff ℝ 1 V) (lo : V 0 = -π) (hi : V π = π)
include smooth lo hi

theorem off (n : ℤ) (hn : n ≠ 0) (x : ℝ) : reading V (1-(n:ℝ)) x = 0 := by
  let k : ℝ := n
  have hk : k ≠ 0 := by unfold k; exact_mod_cast hn
  have d (y : ℝ) : HasDerivAt (fun z => sin (x+k*V z)/k)
      (wave (deriv V y) (V y) (1-(n:ℝ)) x) y := by
    have h := ((((smooth.differentiable (by norm_num) y).hasDerivAt.const_mul k).const_add x).sin).div_const k
    convert h using 1
    simp only [wave,sub_sub_cancel,show (n:ℝ) = k from rfl]
    field_simp
  have c : Continuous (fun y => wave (deriv V y) (V y) (1-(n:ℝ)) x) := by
    have cv := smooth.continuous
    have cd := smooth.continuous_deriv le_rfl
    unfold wave
    fun_prop
  have e : sin (x+k*π) = sin (x+k*(-π)) := by
    rw [show x+k*π = x+k*(-π) + (n:ℝ)*(2*π) by unfold k; ring]
    exact sin_add_int_mul_two_pi _ _
  unfold reading
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => d y)
    (c.intervalIntegrable _ _),hi,lo,e,sub_self,zero_div]

theorem nextSample (x : ℝ) : reading V 1 x = cos x := by
  have eq : (fun y => wave (deriv V y) (V y) 1 x) = fun y => deriv V y * cos x := by
    funext y; simp [wave]
  unfold reading
  rw [eq,intervalIntegral.integral_mul_const,intervalIntegral.integral_deriv_eq_sub
    (fun y _ => smooth.differentiable (by norm_num) y)
    ((smooth.continuous_deriv le_rfl).intervalIntegrable _ _),lo,hi]
  field_simp
  ring

/-- A pulse centred at sample j contributes at precisely one integer sample. -/
theorem echo (j n : ℤ) (x : ℝ) :
    reading V (1-((j-n:ℤ):ℝ)) x = if j = n then cos x else 0 := by
  by_cases h : j = n
  · simp [h,nextSample V smooth lo hi]
  · rw [ite_eq_right h,off V smooth lo hi _ (sub_ne_zero.mpr h)]

theorem block (S : Finset ℤ) (b : ℤ → ℝ) (n : ℤ) (x : ℝ) :
    (∑ j ∈ S, b j * reading V (1-((j-n:ℤ):ℝ)) x) =
      if n ∈ S then b n * cos x else 0 := by
  simp_rw [echo V smooth lo hi]
  simp [mul_ite]

end
end DeepThought.ShearEcho
