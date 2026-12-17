import PrimeDetuning
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination

namespace DeepThought.PrimeCapture
open Real Filter PrimeDetuning
open scoped Topology
noncomputable section

def weight (r v t : ℝ) := r * exp (-(v*t))
def blend (a b w : ℝ) := (a+b*w)/(1+w)
def angle (a b r v t : ℝ) := 2*arctan (blend a b (weight r v t))

theorem half_sine (x : ℝ) : sin (2*arctan x) = 2*x/(1+x^2) := by
  rw [sin_two_mul,sin_arctan,cos_arctan,mul_assoc,div_mul_div_comm,
    ← sq,Real.sq_sqrt (by positivity),mul_one,mul_div_assoc]

theorem speed (a b r v t : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s => blend a b (weight r v s))
      ((a-b)*v*weight r v t/(1+weight r v t)^2) t := by
  have h : HasDerivAt (weight r v) (-v*weight r v t) t := by
    have e := (((hasDerivAt_id' t).const_mul v).neg.exp).const_mul r
    convert e using 1
    · rfl
    unfold weight
    simp only [Pi.neg_apply]
    ring
  have p : 0 < weight r v t := mul_pos hr (exp_pos _)
  have e := ((h.const_mul b).const_add a).div (h.const_add 1) (by positivity)
  convert e using 1
  · rfl
  ring

theorem ode (a b r S : ℝ) (hr : 0 < r) (hs : 0 < S) (ab : a*b = 1) (t : ℝ) :
    let v := (b-a)/(2*S)
    HasDerivAt (angle a b r v)
      (1/S - ((a+b)/2)/S * sin (angle a b r v t)) t := by
  intro v
  have w : 0 < weight r v t := mul_pos hr (exp_pos _)
  have e := (speed a b r v t hr).arctan.const_mul 2
  convert e using 1
  · rfl
  rw [angle,half_sine]
  have z : 0 < 1 + blend a b (weight r v t)^2 := by positivity
  field_simp
  unfold blend
  dsimp [v] at *
  field_simp
  linear_combination -(1 + weight r ((b-a)/(2*S)) t)^2 * ab

theorem limit (a b r v : ℝ) (hv : 0 < v) :
    Tendsto (angle a b r v) atTop (𝓝 (2*arctan a)) := by
  have h : Tendsto (fun t : ℝ => v*t) atTop atTop := tendsto_id.const_mul_atTop hv
  have y : Tendsto (weight r v) atTop (𝓝 0) := by
    simpa [weight,Function.comp_def] using! (tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul r
  have z : Tendsto (fun t => blend a b (weight r v t)) atTop (𝓝 a) := by
    simpa [blend] using! ((y.const_mul b).const_add a).div (y.const_add 1) (by norm_num)
  exact ((continuous_arctan.tendsto a).comp z).const_mul 2

theorem capture (m n : ℕ) (hn : 0 < n)
    (sharp : (right n - left m)*(right n + left m) = 1)
    (k x : ℝ) (hk : 1 < k)
    (lo : k - √(k^2-1) < x) (hi : x < k + √(k^2-1)) :
    ∃ θ : ℝ → ℝ, θ 0 = 2*arctan x ∧
      (∀ t, HasDerivAt θ (right n - left m - k/(right n + left m)*sin (θ t)) t) ∧
      Tendsto θ atTop (𝓝 (2*arctan (k - √(k^2-1)))) ∧
      right n - left m = k/(right n + left m)*sin (2*arctan (k - √(k^2-1))) := by
  let a := k - √(k^2-1)
  let b := k + √(k^2-1)
  let S := right n + left m
  let r := (x-a)/(b-x)
  have ax : a < x := lo
  have xb : x < b := hi
  have hs : 0 < S := by unfold S right left; positivity
  have hr : 0 < r := div_pos (by linarith) (by linarith)
  have ab : a*b = 1 := by
    unfold a b
    nlinarith [Real.sq_sqrt (show 0 ≤ k^2-1 by nlinarith)]
  have sum : (a+b)/2 = k := by unfold a b; ring
  have eq : right n - left m = 1/S := (eq_div_iff hs.ne').mpr sharp
  refine ⟨angle a b r ((b-a)/(2*S)),?_,?_,limit a b r _ (div_pos (by linarith) (by positivity)),?_⟩
  · have z : blend a b r = x := by
      unfold blend
      apply (div_eq_iff (by positivity : 1+r ≠ 0)).mpr
      unfold r
      have p : 0 < b-x := by linarith
      field_simp
      ring
    simp [angle,weight,z]
  · intro t
    have h := ode a b r S hr hs ab t
    dsimp only at h
    rw [sum] at h
    rw [eq]
    exact h
  · change right n - left m = k/S*sin (2*arctan a)
    rw [eq,half_sine]
    field_simp
    nlinarith [congrArg (fun z : ℝ => z*a) sum]

theorem time_scale (a b r S t : ℝ) (hs : 0 < S) :
    angle a b r ((b-a)/(2*S)) (S*t) = angle a b r ((b-a)/2) t := by
  have e : (b-a)/(2*S)*(S*t) = (b-a)/2*t := by field_simp
  simp only [angle,weight,e]

theorem approaching (a b r v : ℝ) (ab : a < b) (hr : 0 < r) (hv : 0 < v) :
    StrictAnti (angle a b r v) ∧ ∀ t, 2*arctan a < angle a b r v t := by
  have pos (t : ℝ) : 0 < weight r v t := mul_pos hr (exp_pos _)
  constructor
  · intro t u h
    have e : weight r v u < weight r v t := by
      unfold weight
      exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by nlinarith)) hr
    apply mul_lt_mul_of_pos_left (Real.arctan_strictMono ?_) (by norm_num : (0:ℝ) < 2)
    change blend a b (weight r v u) < blend a b (weight r v t)
    unfold blend
    apply (div_lt_div_iff₀ (by linarith [pos u]) (by linarith [pos t])).mpr
    nlinarith [mul_pos (sub_pos.mpr ab) (sub_pos.mpr e)]
  · intro t
    unfold angle
    apply mul_lt_mul_of_pos_left (Real.arctan_strictMono ?_) (by norm_num : (0:ℝ) < 2)
    unfold blend
    apply (lt_div_iff₀ (by linarith [pos t])).mpr
    nlinarith [mul_pos (sub_pos.mpr ab) (pos t)]

end
end DeepThought.PrimeCapture
