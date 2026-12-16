import PhaseLift

/-! The one-axis windings classify continuous observations up to
homotopy. A real phase correction can involve every coordinate. -/
namespace DeepThought.PhaseClass
open PhaseLift Filter Real Topology
noncomputable section

variable {X : Type} [TopologicalSpace X]

theorem logarithm (f g : C(X, Circle)) :
    f.Homotopic g ↔ ∃ u : C(X, ℝ), ∀ x, Circle.exp (u x) = g x / f x := by
  constructor
  · rintro ⟨H⟩
    let q : C(unitInterval × X, Circle) := ⟨fun p => H p / f p.2,by fun_prop⟩
    let c := ContinuousMap.const X (0 : ℝ)
    have init : ∀ x, q (0,x) = Circle.exp (c x) := by
      intro x
      change H (0,x) / f x = Circle.exp 0
      rw [H.apply_zero,Circle.exp_zero,div_eq_one]
    let l := Circle.isCoveringMap_exp.liftHomotopy q c init
    refine ⟨⟨fun x => l (1,x),by fun_prop⟩,fun x => ?_⟩
    rw [← H.apply_one x]
    exact congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts q c init) (1,x)
  · rintro ⟨u,h⟩
    exact ⟨{
      toFun := fun p => Circle.exp (p.1.val * u p.2) * f p.2
      continuous_toFun := by fun_prop
      map_zero_left := by intro x; simp
      map_one_left := by intro x; simp [h] }⟩

/-- Replacing finitely many representatives changes no periodic lift.
Taking the limit handles arbitrary simultaneous changes of representative. -/
theorem descend {u : C(Angles, ℝ)} (h : ∀ i, Function.Periodic u (axis i (2*π))) :
    Function.FactorsThrough u wrap := by
  intro x y eq
  let z : ℕ → Angles := fun n j => if j < n then x j else y j
  have step (n : ℕ) : u (z (n+1)) = u (z n) := by
    have e : Circle.exp (x n) = Circle.exp (y n) := congrFun eq n
    obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp e
    have diff : z (n+1) = z n + k • axis n (2*π) := by
      funext j
      by_cases hj : j = n
      · simp [hj,z,axis,hk,zsmul_eq_mul]
      · simp [z,axis,hj,show j < n+1 ↔ j < n by omega]
    rw [diff]
    exact (h n).zsmul k _
  have all (n : ℕ) : u (z n) = u y := by
    induction n with
    | zero => simp [z]
    | succ n ih => exact (step n).trans ih
  have conv : Tendsto z atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with n hn
    exact (ite_eq_left hn).symm
  apply tendsto_nhds_unique ((u.continuous.tendsto _).comp conv)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (all n).symm)

theorem real_difference (f g : Sensor) (same : degree f = degree g) :
    ∃ u : C(Torus, ℝ), ∀ x, Circle.exp (u x) = g x / f x := by
  let d : C(Angles, ℝ) := ⟨fun x => up g x - up f x,by fun_prop⟩
  have hp (i : ℕ) : Function.Periodic d (axis i (2*π)) := by
    intro x
    change up g (x + axis i (2*π)) - up f (x + axis i (2*π)) = up g x - up f x
    have a := translation f i x
    rw [same] at a
    linarith [translation g i x]
  refine ⟨quotient.lift d (descend hp),fun z => ?_⟩
  obtain ⟨x,rfl⟩ := onto z
  have e : quotient.lift d (descend hp) (wrap x) = d x :=
    ContinuousMap.congr_fun (quotient.lift_comp d (descend hp)) x
  rw [e]
  change Circle.exp (up g x - up f x) = _
  rw [Circle.exp_sub,up_spec g,up_spec f]

/-- One loop can be checked even if the readouts disagree elsewhere. -/
def probe (f : Sensor) (i : ℕ) : C(Circle, Circle) :=
  ⟨fun z => f (fun j => if j = i then z else 1), by
    apply f.continuous.comp
    apply continuous_pi
    intro j
    by_cases h : j = i <;> simp [h] <;> fun_prop⟩

theorem axis_value (f : Sensor) (i : ℕ) (s : ℝ) :
    Circle.exp (up f (axis i s)) = probe f i (Circle.exp s) := by
  rw [up_spec f]
  apply congrArg f
  funext j
  change Circle.exp (axis i s j) = if j = i then _ else _
  by_cases h : j = i <;> simp [axis,h]

theorem local_degree {f g : Sensor} {i : ℕ}
    (h : (probe f i).Homotopic (probe g i)) : degree f i = degree g i := by
  obtain ⟨u,hu⟩ := (logarithm _ _).mp h
  let v := fun s => up g (axis i s) - up f (axis i s) - u (Circle.exp s)
  have cont : Continuous (axis i) := by
    apply continuous_pi
    intro j
    by_cases e : j = i <;> simp [axis,e] <;> fun_prop
  have one (s : ℝ) : Circle.exp (v s) = 1 := by
    unfold v
    rw [Circle.exp_sub,Circle.exp_sub,axis_value,axis_value,hu,div_eq_one]
  have e := Circle.isCoveringMap_exp.const_of_comp (show Continuous v by unfold v; fun_prop)
    (fun a b => (one a).trans (one b).symm) (2*π) 0
  have z : axis i 0 = 0 := by ext j; simp [axis]
  have p : Circle.exp (2*π) = 1 := Circle.exp_eq_one.mpr ⟨1,by simp⟩
  simp only [v,p,z,Circle.exp_zero] at e
  have a : (degree f i : ℝ) * (2*π) = (degree g i : ℝ) * (2*π) := by
    linarith [increment f i,increment g i]
  exact_mod_cast mul_right_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) a

theorem restrict {f g : Sensor} (h : f.Homotopic g) (i : ℕ) :
    (probe f i).Homotopic (probe g i) := by
  let line : C(Circle,Torus) := ⟨fun z j => if j = i then z else 1,by
    apply continuous_pi
    intro j
    by_cases e : j = i <;> simp [e] <;> fun_prop⟩
  exact h.comp (ContinuousMap.Homotopic.refl line)

theorem classify (f g : Sensor) : f.Homotopic g ↔ degree f = degree g :=
  ⟨fun h => funext fun i => local_degree (restrict h i),
    fun same => (logarithm f g).mpr (real_difference f g same)⟩

theorem one_at_a_time (f g : Sensor) :
    f.Homotopic g ↔ ∀ i, (probe f i).Homotopic (probe g i) :=
  ⟨restrict,fun h => (classify _ _).mpr (funext fun i => local_degree (h i))⟩

end
end DeepThought.PhaseClass
