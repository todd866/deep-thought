import QuarterTravel
import QuarterSchedule

namespace DeepThought.QuarterSample
open DeepThought.QuarterCircle DeepThought.QuarterLoop DeepThought.QuarterSpeed
open DeepThought.QuarterLift DeepThought.QuarterReadout DeepThought.QuarterTravel
open DeepThought.QuarterSchedule DeepThought.QuarterNoise Real
noncomputable section
variable {c : ℝ} {A : X c}

def initial (hc : 0 < c) (A : X c) := Complex.arg (read hc 1 A : ℂ)

theorem anchored (hc : 0 < c) (γ : Path A A) :
    ∃ f : C(unitInterval, ℝ), f 0 = initial hc A ∧
      ∀ t, Circle.exp (f t) = read hc 1 (γ t) := by
  obtain ⟨g,h⟩ := existsLift hc γ
  refine ⟨⟨fun t => g t - g 0 + initial hc A,by fun_prop⟩,?_,?_⟩
  · change g 0 - g 0 + initial hc A = _
    ring
  · intro t
    change Circle.exp (g t - g 0 + initial hc A) = _
    rw [Circle.exp_add,Circle.exp_sub,h,h,γ.source,initial,Circle.exp_arg,div_mul_cancel]

def gap (V c : ℝ) (τ : ℕ → unitInterval) (i : ℕ) :=
  V * ((τ (i+1):ℝ) - τ i) / √(2*c)

structure Trace (γ : Path A A) (N : ℕ) (τ : ℕ → unitInterval)
    (Y : ℕ → M) (V δ : ℝ) (B : ℝ → M) : Prop where
  first : τ 0 = 0
  last : τ N = 1
  ordered : ∀ i < N, τ i < τ (i+1)
  error : ∀ i ≤ N, QuarterSpeed.sq ((γ (τ i)).val - Y i) ≤ 2*c*(sin δ)^2
  speed : ∀ i < N, ∀ t ∈ Set.Ioo (τ i:ℝ) (τ (i+1):ℝ), ∀ j k,
    HasDerivAt (fun s => (γ (clamp s)).val j k) (B t j k) t
  bound : ∀ i < N, ∀ t ∈ Set.Ioo (τ i:ℝ) (τ (i+1):ℝ), QuarterSpeed.sq (B t) ≤ V^2

variable {N : ℕ} {τ : ℕ → unitInterval} {Y : ℕ → M} {V δ : ℝ} {B : ℝ → M}

theorem samples (hc : 0 < c) (cap : c ≤ 1/4) (hv : 0 ≤ V) (γ : Path A A)
    (tr : Trace γ N τ Y V δ B) :
    accepts c δ (initial hc A) (gap V c τ) Y N (turns hc cap A (.of (.mk γ))).toAdd := by
  obtain ⟨f,h0,hf⟩ := anchored hc γ
  refine ⟨fun i => f (τ i),by simpa only [tr.first] using h0,?_,?_,?_⟩
  · dsimp only
    rw [tr.last,signed hc cap γ f hf,div_mul_cancel₀ _ (by positivity),h0]
    ring
  · intro i hi
    obtain ⟨pos,p,q⟩ := coordinates hc _ _ (hf (τ i))
    exact ⟨_,(γ (τ i)).property.2.1,(γ (τ i)).property.2.2,⟨_,pos.le,p,q⟩,tr.error i hi⟩
  intro i hi
  have time : (τ i:ℝ) < τ (i+1) := tr.ordered i hi
  let P := fun t => (γ (clamp t)).val
  let θ := fun t => f (clamp t)
  let r := fun t => ‖signal 1 (P t)‖
  have cont : Continuous θ := f.continuous.comp continuous_projIcc
  have pol (s : ℝ) : 0 < r s ∧ u (P s) = r s*cos (θ s) ∧ v (P s) = r s*sin (θ s) :=
    coordinates hc _ _ (hf (clamp s))
  have diff (t : ℝ) (ht : t ∈ Set.Ioo (τ i:ℝ) (τ (i+1):ℝ)) :
      DifferentiableAt ℝ r t ∧ DifferentiableAt ℝ θ t := by
    obtain ⟨p,q⟩ := velocity P (B t) t (tr.speed i hi t ht)
    exact smoothPolar _ _ _ _ t p.differentiableAt q.differentiableAt cont.continuousAt pol
  have h := budget P B r θ (deriv r) (deriv θ) (τ i) (τ (i+1)) c V time cont.continuousOn
    (fun t ht => (diff t ht).2.hasDerivAt) (fun t ht => (diff t ht).1.hasDerivAt)
    (tr.speed i hi) (fun t ht => ⟨(γ (clamp t)).property.2.1,(γ (clamp t)).property.2.2,tr.bound i hi t ht⟩)
    (fun t _ => (pol t).2)
  have eq (j : ℕ) : θ (τ j) = f (τ j) := by
    unfold θ clamp
    rw [Set.projIcc_of_mem _ (τ j).property]
  rw [eq,eq] at h
  have pos : 0 < 2*c := by positivity
  unfold gap
  rw [le_div_iff₀ (sqrt_pos.mpr pos)]
  have dt := sub_pos.mpr time
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_abs,sq_sqrt pos.le,mul_pow,mul_comm _ (2*c)]
  exact h

variable {B' : ℝ → M} {γ η : Path A A}

theorem distinguish (hc : 0 < c) (cap : c ≤ 1/4) (hv : 0 ≤ V)
    (hd : 0 ≤ δ) (small : 2*δ < π)
    (p : Trace γ N τ Y V δ B) (q : Trace η N τ Y V δ B')
    (limit : reach (δ/π) (fun i => gap V c τ i/π) N < 1) :
    Path.Homotopic γ η := by
  have a := samples hc cap hv γ p
  have b := samples hc cap hv η q
  have le {m n : ℤ} (ha : accepts c δ (initial hc A) (gap V c τ) Y N m)
      (hb : accepts c δ (initial hc A) (gap V c τ) Y N n) : m ≤ n := by
    have h := (scheduleBound hc hd small ha hb).trans_lt limit
    have k : m - n < 1 := by exact_mod_cast h
    omega
  have eq := le_antisymm (le a b) (le b a)
  have he := (turns hc cap A).injective (Multiplicative.toAdd.injective eq)
  exact Quotient.exact (congrArg CategoryTheory.End.asHom he)

theorem uniform (hc : 0 < c) (cap : c ≤ 1/4) (hv : 0 ≤ V)
    (hd : 0 ≤ δ) (small : 2*δ < π)
    (p : Trace γ N τ Y V δ B) (q : Trace η N τ Y V δ B')
    (limit : ∀ i < N, gap V c τ i < π-2*δ) :
    Path.Homotopic γ η := by
  apply distinguish hc cap hv hd small p q
  have bound (i : ℕ) (hi : i ≤ N) :
      reach (δ/π) (fun j => gap V c τ j/π) i ≤ δ/π := by
    induction i with
    | zero => rw [reach]; positivity
    | succ i ih =>
      have g : gap V c τ i/π < 1-2*(δ/π) := by
        rw [div_lt_iff₀ pi_pos]
        field_simp
        linarith [limit i hi]
      have e := ih (Nat.le_of_succ_le hi)
      rw [reach,snap]
      apply (min_le_right _ _).trans
      apply add_le_of_nonpos_left
      have z : ⌊reach (δ/π) (fun j => gap V c τ j/π) i + gap V c τ i/π + δ/π⌋ < 1 :=
        Int.floor_lt.mpr (by push_cast; linarith)
      exact_mod_cast (Int.lt_add_one_iff.mp z)
  exact (bound N le_rfl).trans_lt ((div_lt_one pi_pos).mpr (by linarith))

end
end DeepThought.QuarterSample
