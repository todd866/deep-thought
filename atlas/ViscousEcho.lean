import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

namespace DeepThought.ViscousEcho

variable {K X Y Z : Type} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

/-- Remove the record of a particular solution by adding a homogeneous one. -/
theorem silentLift (L : X →ₗ[K] Y) (P : X →ₗ[K] Z)
    (source : Function.Surjective L)
    (echo : ∀ z, ∃ v, L v = 0 ∧ P v = z) (y : Y) :
    ∃ w, L w = y ∧ P w = 0 := by
  obtain ⟨p,hp⟩ := source y
  obtain ⟨v,hv,pv⟩ := echo (P p)
  exact ⟨p-v, by rw [map_sub,hp,hv,sub_zero], by rw [map_sub,pv,sub_self]⟩

/-- A single polynomial construction works at every viscosity.
The final coefficient, and hence its residual norm, is independent of ν. -/
theorem cancellation (L D : X →ₗ[K] Y) (P : X →ₗ[K] Z)
    (source : Function.Surjective L)
    (echo : ∀ z, ∃ v, L v = 0 ∧ P v = z) (z : Z) (n : ℕ) :
    ∃ (u : K → X) (last : X), ∀ ν : K, P (u ν) = z ∧
      L (u ν) - ν • D (u ν) = -(ν^(n+1) • D last) := by
  induction n with
  | zero =>
    obtain ⟨v,hv,pv⟩ := echo z
    exact ⟨fun _ => v,v,fun ν => ⟨pv,by simp [hv]⟩⟩
  | succ n ih =>
    obtain ⟨u,last,h⟩ := ih
    obtain ⟨w,hw,pw⟩ := silentLift L P source echo (D last)
    refine ⟨fun ν => u ν + ν^(n+1) • w,w,fun ν => ?_⟩
    obtain ⟨a,b⟩ := h ν
    constructor
    · simp [map_add,map_smul,a,pw]
    · rw [map_add,map_smul,hw,map_add,map_smul,sub_eq_iff_eq_add.mp b]
      module

/-- Opposite flows admit one common noisy past and separated forecasts. -/
theorem minimax {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a guess ε : R) (close : 1-ε ≤ a) :
    1-ε ≤ |guess-a| ∨ 1-ε ≤ |guess+a| := by
  by_contra! h
  linarith [neg_le_abs (guess-a), le_abs_self (guess+a)]

end DeepThought.ViscousEcho

namespace DeepThought.ViscousEcho
variable {K : Type} [Field K]

/-- After substituting ds/dt = 1-νs, the physical residual is affine in ν.
p is ∂ₛw, b is the shear term, and d is the spatial Laplacian. -/
theorem clockResidual (ν s p b d : K) :
    (1-ν*s)*p + (1-ν*s)*b - ν*d = (p+b) - ν*(s*(p+b)+d) := by ring

end DeepThought.ViscousEcho
