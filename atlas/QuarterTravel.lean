import QuarterLift
namespace DeepThought.QuarterTravel
open DeepThought.QuarterCircle DeepThought.QuarterLoop DeepThought.QuarterSpeed
open DeepThought.QuarterLift DeepThought.QuarterReadout Real Filter
noncomputable section

theorem smoothPolar (x y r θ : ℝ → ℝ) (t : ℝ)
    (dx : DifferentiableAt ℝ x t) (dy : DifferentiableAt ℝ y t)
    (ct : ContinuousAt θ t)
    (eq : ∀ s, 0 < r s ∧ x s = r s*cos (θ s) ∧ y s = r s*sin (θ s)) :
    DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ θ t := by
  have e (s : ℝ) : x s ^ 2 + y s ^ 2 = r s ^ 2 := by
    rw [(eq s).2.1,(eq s).2.2]
    linear_combination r s ^ 2 * sin_sq_add_cos_sq (θ s)
  have dr : DifferentiableAt ℝ r t := by
    have h : x t ^ 2 + y t ^ 2 ≠ 0 := by rw [e]; exact pow_ne_zero _ (eq t).1.ne'
    apply (((dx.pow 2).add (dy.pow 2)).sqrt h).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => by
      change r s = √(x s ^ 2 + y s ^ 2)
      rw [e,sqrt_sq (eq s).1.le]
  let g := fun s => (y s*cos (θ t)-x s*sin (θ t))/r s
  have dg : DifferentiableAt ℝ g t :=
    ((dy.mul_const _).sub (dx.mul_const _)).div dr (eq t).1.ne'
  have eg (s : ℝ) : g s = sin (θ s-θ t) := by
    unfold g
    rw [(eq s).2.1,(eq s).2.2,sin_sub,div_eq_iff (eq s).1.ne']
    ring
  have da : DifferentiableAt ℝ arcsin (g t) := by
    rw [differentiableAt_arcsin,eg]
    norm_num
  refine ⟨dr,((da.comp t dg).add_const (θ t)).congr_of_eventuallyEq ?_⟩
  have near : ∀ᶠ s in nhds t, θ s - θ t ∈ Set.Ioo (-(π/2)) (π/2) :=
    (ct.sub continuousAt_const).eventually (isOpen_Ioo.mem_nhds (by
      simp only [Set.mem_Ioo,Pi.sub_apply,sub_self]; constructor <;> linarith [pi_pos]))
  filter_upwards [near] with s hs
  change θ s = arcsin (g s) + θ t
  rw [eg,arcsin_sin hs.1.le hs.2.le,sub_add_cancel]

def clamp := Set.projIcc (0:ℝ) 1 zero_le_one

theorem travel {c : ℝ} (hc : 0 < c) (cap : c ≤ 1/4) {A : X c} (γ : Path A A)
    (B : ℝ → M) (V : ℝ)
    (speed : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i j,
      HasDerivAt (fun s => (γ (clamp s)).val i j) (B t i j) t)
    (bound : ∀ t ∈ Set.Ioo (0:ℝ) 1, QuarterSpeed.sq (B t) ≤ V^2) :
    2*c*(((turns hc cap A (.of (.mk γ))).toAdd : ℝ)*(2*π))^2 ≤ V^2 := by
  obtain ⟨f,hf⟩ := existsLift hc γ
  let P := fun t => (γ (clamp t)).val
  let θ := fun t => f (clamp t)
  let r := fun t => ‖signal 1 (P t)‖
  have cont : Continuous θ := f.continuous.comp continuous_projIcc
  have pol (s : ℝ) : 0 < r s ∧ u (P s) = r s*cos (θ s) ∧ v (P s) = r s*sin (θ s) :=
    coordinates hc _ _ (hf (clamp s))
  have diff (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
      DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ θ t := by
    obtain ⟨p,q⟩ := velocity P (B t) t (speed t ht)
    exact smoothPolar _ _ _ _ t p.differentiableAt q.differentiableAt cont.continuousAt pol
  have h := budget P B r θ (deriv r) (deriv θ) 0 1 c V zero_lt_one cont.continuousOn
    (fun t ht => (diff t ht).2.hasDerivAt) (fun t ht => (diff t ht).1.hasDerivAt)
    speed (fun t ht => ⟨(γ (clamp t)).property.2.1,(γ (clamp t)).property.2.2,bound t ht⟩)
    (fun t _ => (pol t).2)
  have h0 : clamp 0 = 0 := Set.projIcc_of_mem _ (Set.left_mem_Icc.mpr zero_le_one)
  have h1 : clamp 1 = 1 := Set.projIcc_of_mem _ (Set.right_mem_Icc.mpr zero_le_one)
  rw [signed hc cap γ f hf,div_mul_cancel₀ _ (by positivity)]
  simpa [θ,h0,h1] using h

end
end DeepThought.QuarterTravel
