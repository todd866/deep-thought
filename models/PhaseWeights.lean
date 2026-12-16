import PhaseClass
import Mathlib.Topology.Algebra.Group.Basic

/-! Every winding list of finite support occurs. The resulting finite
product represents the entire homotopy class. -/
namespace DeepThought.PhaseWeights
open PhaseLift PhaseClass Real
noncomputable section

theorem measure {f : Sensor} {u : C(Angles,ℝ)} (h : Lifts f u) (i : ℕ) :
    u (axis i (2*π)) - u 0 = degree f i * (2*π) := by
  let d := fun x => u x - up f x
  have one (x : Angles) : Circle.exp (d x) = 1 := by
    unfold d
    rw [Circle.exp_sub,h,up_spec f,div_eq_one]
  have same := Circle.isCoveringMap_exp.const_of_comp (show Continuous d by unfold d; fun_prop)
    (fun a b => (one a).trans (one b).symm) (axis i (2*π)) 0
  unfold d at same
  linarith [increment f i]

def weight (N : ℕ) (k : ℕ → ℤ) : Sensor :=
  ⟨fun z => ∏ i ∈ Finset.range N, z i ^ k i,by
    induction N with
    | zero => simp; exact continuous_const
    | succ N ih =>
      simp only [Finset.prod_range_succ]
      exact ih.mul ((continuous_apply N).zpow _)⟩

def linear (N : ℕ) (k : ℕ → ℤ) : C(Angles,ℝ) :=
  ⟨fun x => ∑ i ∈ Finset.range N, (k i:ℝ)*x i,by fun_prop⟩

theorem phases (N : ℕ) (k : ℕ → ℤ) : Lifts (weight N k) (linear N k) := by
  intro x
  change Circle.exp (∑ i ∈ Finset.range N, (k i:ℝ)*x i) =
    ∏ i ∈ Finset.range N, Circle.exp (x i) ^ k i
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,Finset.sum_range_succ,Circle.exp_add,ih,
      ← zsmul_eq_mul,Circle.exp_zsmul]

theorem read (N : ℕ) (k : ℕ → ℤ) (i : ℕ) :
    degree (weight N k) i = if i < N then k i else 0 := by
  have p := (measure (phases N k) i).symm
  have q : (degree (weight N k) i : ℝ)*(2*π) =
      (↑(if i < N then k i else 0 : ℤ) : ℝ)*(2*π) := by
    rw [p]
    simp [linear,axis,Finset.sum_ite_eq',ite_mul]
  exact_mod_cast mul_right_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) q

theorem represent (f : Sensor) :
    ∃ N, f.Homotopic (weight N (degree f)) := by
  obtain ⟨N,hN⟩ := PhaseLift.finite f
  refine ⟨N,(classify _ _).mpr (funext fun i => ?_)⟩
  rw [read]
  split
  · rfl
  · exact hN i (by omega)

end
end DeepThought.PhaseWeights
