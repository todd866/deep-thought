import HiddenHarmonic

namespace DeepThought.GradientBudget
open Real Set
noncomputable section

/-- Subtract the uniform floor before using the bound on compression. -/
theorem subtractFloor (r m c : ℝ) (h : m ≤ r) (u : c ≤ 1) :
    c*r ≤ r-m+c*m := by
  linarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr h)]

private theorem compare (f z : ℝ → ℝ)
    (d : ∀ t ≥ 0, HasDerivAt f (z t) t) (b : ∀ t ≥ 0, z t ≤ 0)
    (t : ℝ) (p : 0 ≤ t) : f t ≤ f 0 := by
  have h : AntitoneOn f (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => (d s (interior_subset hs)).deriv.le.trans (b s (interior_subset hs)))
  exact h (mem_Ici.mpr le_rfl) (mem_Ici.mpr p) p

theorem entropy (H rate : ℝ → ℝ) (start : H 0 = 0)
    (d : ∀ t ≥ 0, HasDerivAt H (rate t) t)
    (b : ∀ t ≥ 0, rate t ≤ 1 - exp (-t)) (t : ℝ) (p : 0 ≤ t) :
    H t ≤ t - 1 + exp (-t) := by
  have h := compare (fun x => H x - x - exp (-x))
    (fun x => rate x - 1 - exp (-x)*(-1))
    (fun x hx => ((d x hx).sub (hasDerivAt_id' x)).sub (hasDerivAt_id' x).neg.exp)
    (fun x hx => by linarith [b x hx]) t p
  simp only [start, neg_zero, exp_zero] at h
  linarith

/-- Includes all moments of order 1+a for a positive real a. -/
theorem moment (M rate : ℝ → ℝ) (a : ℝ) (pa : 0 < a) (start : M 0 = 1)
    (d : ∀ t ≥ 0, HasDerivAt M (rate t) t)
    (b : ∀ t ≥ 0, rate t ≤ a*(M t - exp (-(a+1)*t))) (t : ℝ) (p : 0 ≤ t) :
    exp (-a*t)*M t ≤ (a+1 + a*exp (-(2*a+1)*t))/(2*a+1) := by
  let k := 2*a+1
  have pk : 0 < k := by unfold k; positivity
  have h := compare (fun x => k*(exp (-a*x)*M x) - a*exp (-k*x))
    (fun x => k*(exp (-a*x)*(-a*1)*M x + exp (-a*x)*rate x) -
      a*(exp (-k*x)*(-k*1)))
    (fun x hx => by
      exact (((((hasDerivAt_id' x).const_mul (-a)).exp.mul
        (d x hx)).const_mul k).sub ((((hasDerivAt_id' x).const_mul (-k)).exp).const_mul a)))
    (fun x hx => by
      have e : exp (-k*x) = exp (-a*x)*exp (-(a+1)*x) := by
        rw [← exp_add]
        unfold k
        ring_nf
      rw [e]
      linarith [mul_le_mul_of_nonneg_left (b x hx)
        (show 0 ≤ k*exp (-a*x) by positivity)]) t p
  simp only [start, mul_zero, exp_zero, mul_one] at h
  rw [le_div_iff₀ pk]
  change _ ≤ a+1 + a*exp (-k*t)
  linarith [show k = 2*a+1 from rfl]

end
end DeepThought.GradientBudget
