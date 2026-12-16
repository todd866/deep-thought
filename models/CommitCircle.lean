import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-! A reversible gate may copy a phase into a circular register in
one discrete step. No jointly continuous write starting from a common
blank on that same circle can distinguish all antipodes. -/
namespace DeepThought.CommitCircle
noncomputable section

def gate : (Circle × Circle) ≃ₜ (Circle × Circle) where
  toFun s := (s.1, s.1 * s.2)
  invFun s := (s.1, s.1⁻¹ * s.2)
  left_inv s := by simp
  right_inv s := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem copy (z : Circle) : gate (z,1) = (z,z) := by simp [gate]

variable (H : C(unitInterval × Circle, Circle)) {m : Circle} (start : ∀ z, H (0,z) = m)
include start

/-- The blank supplies one common starting lift. -/
theorem unwrap : ∃ f : C(Circle, ℝ), ∀ z, Circle.exp (f z) = H (1,z) := by
  obtain ⟨x,hx⟩ := Circle.exp_surjective m
  let c := ContinuousMap.const Circle x
  have init : ∀ z, H (0,z) = Circle.exp (c z) := fun z => (start z).trans hx.symm
  let L := Circle.isCoveringMap_exp.liftHomotopy H c init
  refine ⟨⟨fun z => L (1,z), L.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  intro z
  exact congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H c init) (1,z)

theorem antipodes : ∃ z : Circle, H (1,z) = H (1,-z) := by
  obtain ⟨f,h⟩ := unwrap H start
  let g := fun z : Circle => f z - f (-z)
  have cont : Continuous g := f.continuous.sub (f.continuous.comp continuous_neg)
  have opp : g (-1) = -g 1 := by simp [g]
  have hit : 0 ∈ Set.range g := by
    rcases le_total (g 1) 0 with h | h
    · exact intermediate_value_univ 1 (-1) cont ⟨h, by linarith⟩
    · exact intermediate_value_univ (-1) 1 cont ⟨by linarith, h⟩
  obtain ⟨z,hz⟩ := hit
  exact ⟨z, by rw [← h, ← h, show f z = f (-z) from sub_eq_zero.mp hz]⟩

theorem no_copy : ¬ ∃ g : Circle → Circle, ∀ z, g (H (1,z)) = z := by
  rintro ⟨g,h⟩
  obtain ⟨z,hz⟩ := antipodes H start
  have e := congrArg g hz
  rw [h,h] at e
  have nz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
  have ne : (z : ℂ) = -(z : ℂ) := congrArg (fun u : Circle => (u : ℂ)) e
  exact nz (by linear_combination (norm := ring) ne / 2)

end
end DeepThought.CommitCircle
