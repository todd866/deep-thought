import PhaseWeights
import PhaseScan

/-! If the observation respects independent composition of inputs,
its winding data determine the entire observation. This assumption
can fail even for a smooth, jointly responsive sensor. -/
namespace DeepThought.PhaseCharacter
open PhaseLift PhaseClass PhaseScan PhaseWeights Set
noncomputable section

def Composes (f : Sensor) := ∀ x y, f (x*y) = f x * f y

theorem rigid {f g : Sensor} (a : Composes f) (b : Composes g) (h : f.Homotopic g) :
    f = g := by
  obtain ⟨u,hu⟩ := (logarithm _ _).mp h
  obtain ⟨p,_,top⟩ := isCompact_univ.exists_isMaxOn univ_nonempty u.continuous.continuousOn
  have maxp (z : Torus) : u z ≤ u p := top (mem_univ z)
  apply ContinuousMap.ext
  intro x
  let d := fun y => u (x*y) - u y
  have image (y : Torus) : Circle.exp (d y) = g x / f x := by
    unfold d
    rw [Circle.exp_sub,hu,hu,a,b,mul_div_mul_comm,mul_div_cancel_right]
  have eq := Circle.isCoveringMap_exp.const_of_comp (show Continuous d by unfold d; fun_prop)
    (fun y z => (image y).trans (image z).symm) p (x⁻¹*p)
  have left : d p ≤ 0 := sub_nonpos.mpr (maxp _)
  have right : 0 ≤ d (x⁻¹*p) := by
    unfold d
    rw [mul_inv_cancel_left]
    exact sub_nonneg.mpr (maxp _)
  have zero : d p = 0 := le_antisymm left (eq.symm ▸ right)
  have value := image p
  rw [zero,Circle.exp_zero,eq_comm,div_eq_one] at value
  exact value.symm

theorem character (N : ℕ) (k : ℕ → ℤ) : Composes (weight N k) := by
  intro x y
  simp [weight,mul_zpow,Finset.prod_mul_distrib]

theorem exact {f : Sensor} (h : Composes f) :
    ∃ N, f = weight N (degree f) := by
  obtain ⟨N,e⟩ := represent f
  exact ⟨N,rigid h (character _ _) e⟩

theorem observed {f g : Sensor} (a : Composes f) (b : Composes g) :
    (∀ t ∈ Icc (0:ℝ) 1, f (scan t) = g (scan t)) ↔ f = g := by
  refine ⟨fun h => rigid a b (reconstruct h),?_⟩
  rintro rfl _ _
  rfl

end
end DeepThought.PhaseCharacter
