import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-! Unwrap a single circle-valued observation of countably many phases.
The product of exponentials is an open quotient. No covering assumption
is made about this infinite product. -/
namespace DeepThought.PhaseLift
open Real Topology Filter
noncomputable section

abbrev Angles := ℕ → ℝ
abbrev Torus := ℕ → Circle
abbrev Sensor := C(Torus, Circle)

def wrap : C(Angles, Torus) :=
  ⟨fun x i => Circle.exp (x i),continuous_pi (fun i => by fun_prop)⟩

theorem onto : Function.Surjective wrap := by
  intro z
  choose x hx using fun i => Circle.exp_surjective (z i)
  exact ⟨x,funext hx⟩

theorem quotient : IsQuotientMap wrap := by
  have op : IsOpenMap wrap :=
    IsOpenMap.piMap (f := fun _ : ℕ => (Circle.exp : ℝ → Circle))
      (fun _ => Circle.isCoveringMap_exp.isOpenMap)
      (Eventually.of_forall fun _ => Circle.exp_surjective)
  exact op.isQuotientMap wrap.continuous onto

def Lifts (f : Sensor) (u : C(Angles, ℝ)) := ∀ x, Circle.exp (u x) = f (wrap x)

theorem unwrap (f : Sensor) : ∃ u, Lifts f u := by
  let h : C(unitInterval × Angles, Circle) :=
    ⟨fun p => f (wrap (p.1.val • p.2)), by fun_prop⟩
  obtain ⟨a,ha⟩ := Circle.exp_surjective (f (wrap 0))
  let c := ContinuousMap.const Angles a
  have start : ∀ x, h (0,x) = Circle.exp (c x) := by
    intro x
    change f (wrap ((0:ℝ) • x)) = Circle.exp a
    rwa [zero_smul,eq_comm]
  let l := Circle.isCoveringMap_exp.liftHomotopy h c start
  refine ⟨⟨fun x => l (1,x),by fun_prop⟩,fun x => ?_⟩
  have endpt := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts h c start) (1,x)
  change Circle.exp (l (1,x)) = f (wrap ((1:ℝ) • x)) at endpt
  rwa [one_smul] at endpt

def up (f : Sensor) := (unwrap f).choose

theorem up_spec (f : Sensor) : Lifts f (up f) := (unwrap f).choose_spec

def axis (i : ℕ) (a : ℝ) : Angles := fun j => if j = i then a else 0

theorem period (i : ℕ) (x : Angles) :
    wrap (x + axis i (2*π)) = wrap x := by
  funext j
  change Circle.exp (x j + axis i (2*π) j) = Circle.exp (x j)
  by_cases eq : j = i
  · simpa only [axis,eq,↓reduceIte] using Circle.periodic_exp (x i)
  · simp [axis,eq]

theorem integral (f : Sensor) (i : ℕ) :
    ∃ k : ℤ, up f (axis i (2*π)) - up f 0 = k * (2*π) := by
  rw [← Circle.exp_eq_one,Circle.exp_sub,up_spec f,up_spec f,div_eq_one]
  exact congrArg f (by simpa using period i 0)

def degree (f : Sensor) (i : ℕ) := (integral f i).choose

theorem increment (f : Sensor) (i : ℕ) :
    up f (axis i (2*π)) - up f 0 = degree f i * (2*π) := (integral f i).choose_spec

theorem translation (f : Sensor) (i : ℕ) (x : Angles) :
    up f (x + axis i (2*π)) - up f x = degree f i * (2*π) := by
  let d := fun y => up f (y + axis i (2*π)) - up f y
  have hd : ∀ y, Circle.exp (d y) = 1 := by
    intro y
    unfold d
    rw [Circle.exp_sub,up_spec f,up_spec f,period,div_eq_one]
  have b := Circle.isCoveringMap_exp.const_of_comp
    (show Continuous d by unfold d; fun_prop) (fun a b => (hd a).trans (hd b).symm) x 0
  simpa only [d,zero_add,increment] using b

theorem finite (f : Sensor) : ∃ N, ∀ i ≥ N, degree f i = 0 := by
  have conv : Tendsto (fun i => axis i (2*π)) atTop (𝓝 (0 : Angles)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with i hi
    simp [axis,hi.ne]
  have small := ((up f).continuous.continuousAt.tendsto.comp conv).sub_const (up f 0)
  rw [sub_self] at small
  have e := small.eventually (Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)
  obtain ⟨N,hN⟩ := eventually_atTop.1 e
  refine ⟨N,fun i hi => ?_⟩
  have h : up f (axis i (2*π)) - up f 0 ∈ Set.Ioo (-π) π := hN i hi
  rw [increment] at h
  rcases lt_trichotomy (degree f i) 0 with a|a|a
  · have m : (degree f i : ℝ) ≤ -1 := by exact_mod_cast (show degree f i ≤ -1 by omega)
    nlinarith [h.1,pi_pos]
  · exact a
  · have m : 1 ≤ (degree f i : ℝ) := by exact_mod_cast (show 1 ≤ degree f i by omega)
    nlinarith [h.2,pi_pos]

end
end DeepThought.PhaseLift
