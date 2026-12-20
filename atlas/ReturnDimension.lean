import Mathlib

namespace DeepThought.ReturnDimension
open Module Real
noncomputable section
variable {X V H Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Follow-up response minus the response with the hidden state held at baseline. -/
def residual (v : X → V) (h : X → H) (r : V × H → Y) (a x : X) :=
  r (v x, h x) - r (v x, h a)

theorem factor (v : X → V) (h : X → H) (r : V × H → Y) (a : X)
    (hv : DifferentiableAt ℝ v a) (hh : DifferentiableAt ℝ h a)
    (hr : DifferentiableAt ℝ r (v a, h a)) (u : X) :
    fderiv ℝ (residual v h r a) a u =
      fderiv ℝ r (v a, h a) (0, fderiv ℝ h a u) := by
  have m := hr.hasFDerivAt.comp a (hv.hasFDerivAt.prodMk hh.hasFDerivAt)
  have n := hr.hasFDerivAt.comp a (hv.hasFDerivAt.prodMk (hasFDerivAt_const (𝕜 := ℝ) (h a) a))
  have e := (m.sub n).fderiv
  unfold residual
  rw [show fderiv ℝ (fun x => r (v x, h x) - r (v x, h a)) a = _ from e]
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ← map_sub]
  simp

theorem dimension [FiniteDimensional ℝ H]
    (v : X → V) (h : X → H) (r : V × H → Y) (a : X)
    (hv : DifferentiableAt ℝ v a) (hh : DifferentiableAt ℝ h a)
    (hr : DifferentiableAt ℝ r (v a, h a)) :
    finrank ℝ (LinearMap.range (fderiv ℝ (residual v h r a) a).toLinearMap) ≤
      finrank ℝ H := by
  let B := (fderiv ℝ r (v a, h a)).toLinearMap.comp (LinearMap.inr ℝ V H)
  apply le_trans _ (LinearMap.finrank_range_le B)
  apply Submodule.finrank_mono
  rintro _ ⟨u, rfl⟩
  exact ⟨fderiv ℝ h a u, (factor v h r a hv hh hr u).symm⟩

theorem twoStep [FiniteDimensional ℝ H]
    (A : V →ₗ[ℝ] V) (B : H →ₗ[ℝ] V) (C : V →ₗ[ℝ] H)
    (R : V →ₗ[ℝ] V) (e : ∀ x, R x = A (A x) + B (C x)) :
    finrank ℝ (LinearMap.range (R - A.comp A)) ≤ finrank ℝ H := by
  apply le_trans _ (LinearMap.finrank_range_le B)
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact ⟨C x, by simp [e]⟩

/-- A return within strictly less than unit relative error of sign reversal
forces the intermediate hidden derivative to be injective. -/
theorem robust [FiniteDimensional ℝ H]
    (v : X → V) (h : X → H) (r : V × H → X) (a : X)
    (hv : DifferentiableAt ℝ v a) (hh : DifferentiableAt ℝ h a)
    (hr : DifferentiableAt ℝ r (v a, h a))
    (good : ∀ u : X, u ≠ 0 → ‖fderiv ℝ (residual v h r a) a u + u‖ < ‖u‖) :
    FiniteDimensional ℝ X ∧ finrank ℝ X ≤ finrank ℝ H := by
  have inj : Function.Injective (fderiv ℝ h a).toLinearMap := by
    intro x y e
    change fderiv ℝ h a x = fderiv ℝ h a y at e
    by_contra ne
    have q := good (x-y) (sub_ne_zero.mpr ne)
    rw [factor v h r a hv hh hr, map_sub, e, sub_self] at q
    have z : ((0:V), (0:H)) = 0 := rfl
    rw [z, map_zero, zero_add] at q
    exact (lt_irrefl _ q)
  exact ⟨FiniteDimensional.of_injective _ inj, LinearMap.finrank_le_finrank_of_injective inj⟩

/-- A silent visible derivative removes the need for an experimental reset. -/
theorem silent (v : X → V) (h : X → H) (r : V × H → Y) (a : X)
    (hv : HasFDerivAt v (0 : X →L[ℝ] V) a) (hh : DifferentiableAt ℝ h a)
    (hr : DifferentiableAt ℝ r (v a, h a)) :
    fderiv ℝ (residual v h r a) a = fderiv ℝ (fun x => r (v x, h x)) a := by
  have m := hr.hasFDerivAt.comp a (hv.prodMk hh.hasFDerivAt)
  ext u
  rw [factor v h r a hv.differentiableAt hh hr]
  exact (congrArg (fun f : X →L[ℝ] Y => f u) m.fderiv).symm

/-- A rank gain between two observations needs at least that many hidden coordinates.
Both observations may be derivatives of nonlinear response maps. -/
theorem rankGain [FiniteDimensional ℝ X] [FiniteDimensional ℝ H]
    (v : X → V) (h : X → H) (r : V × H → Y) (a : X)
    (hv : DifferentiableAt ℝ v a) (hh : DifferentiableAt ℝ h a)
    (hr : DifferentiableAt ℝ r (v a, h a)) :
    finrank ℝ (LinearMap.range (fderiv ℝ (fun x => r (v x, h x)) a).toLinearMap) ≤
      finrank ℝ (LinearMap.range (fderiv ℝ v a).toLinearMap) + finrank ℝ H := by
  let A := (fderiv ℝ v a).toLinearMap
  let J := (fderiv ℝ (fun x => r (v x, h x)) a).toLinearMap
  let P := A.range.subtype.prodMap (LinearMap.id : H →ₗ[ℝ] H)
  let L := (fderiv ℝ r (v a, h a)).toLinearMap.comp P
  have e : LinearMap.range J ≤ LinearMap.range L := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(⟨A x, x, rfl⟩, fderiv ℝ h a x), ?_⟩
    have d := hr.hasFDerivAt.comp a (hv.hasFDerivAt.prodMk hh.hasFDerivAt)
    exact (congrArg (fun f : X →L[ℝ] Y => f x) d.fderiv).symm
  apply (Submodule.finrank_mono e).trans
  apply (LinearMap.finrank_range_le L).trans
  change finrank ℝ (↥A.range × H) ≤ finrank ℝ ↥A.range + finrank ℝ H
  rw [Module.finrank_prod]

/-- A small visible signal is meaningful only with a bound on its later gain. -/
theorem nearSilent [FiniteDimensional ℝ H]
    (v : X → V) (h : X → H) (r : V × H → X) (a : X)
    (hv : DifferentiableAt ℝ v a) (hh : DifferentiableAt ℝ h a)
    (hr : DifferentiableAt ℝ r (v a, h a))
    (ε L δ : ℝ) (hL : 0 ≤ L) (budget : δ + L*ε < 1)
    (small : ∀ u, ‖fderiv ℝ v a u‖ ≤ ε * ‖u‖)
    (gain : ∀ z, ‖fderiv ℝ r (v a, h a) (z, 0)‖ ≤ L * ‖z‖)
    (echo : ∀ u, ‖fderiv ℝ (fun x => r (v x, h x)) a u + u‖ ≤ δ * ‖u‖) :
    FiniteDimensional ℝ X ∧ finrank ℝ X ≤ finrank ℝ H := by
  apply robust v h r a hv hh hr
  intro u hu
  let D := fderiv ℝ r (v a, h a)
  let z := fderiv ℝ v a u
  let w := fderiv ℝ h a u
  have m := hr.hasFDerivAt.comp a (hv.hasFDerivAt.prodMk hh.hasFDerivAt)
  have q : fderiv ℝ (fun x => r (v x, h x)) a u = D (z,w) :=
    congrArg (fun f : X →L[ℝ] X => f u) m.fderiv
  have t := echo u
  rw [q] at t
  rw [factor v h r a hv hh hr]
  change ‖D (0,w) + u‖ < ‖u‖
  have eq : D (0,w) + u = (D (z,w) + u) - D (z,0) := by
    rw [add_sub_right_comm, ← map_sub]
    simp
  rw [eq]
  apply lt_of_le_of_lt (norm_sub_le _ _)
  have g := (gain z).trans (mul_le_mul_of_nonneg_left (small u) hL)
  have b := mul_lt_mul_of_pos_right budget (norm_pos_iff.mpr hu)
  change ‖D (z,0)‖ ≤ L * (ε * ‖u‖) at g
  linarith

def rotate (t : ℝ) (p : V × V) : V × V :=
  (cos t • p.1 - sin t • p.2, sin t • p.1 + cos t • p.2)

theorem flow (s t : ℝ) (p : V × V) :
    rotate s (rotate t p) = rotate (s+t) p := by
  ext <;> simp only [rotate, sin_add, cos_add] <;> module

theorem reverse (t : ℝ) (p : V × V) : rotate (-t) (rotate t p) = p := by
  rw [flow]
  simp [rotate]

theorem dark (x : V) : rotate (π/2) (x,0) = (0,x) := by simp [rotate]

theorem returnSignal (x : V) : rotate (π/2) (rotate (π/2) (x,0)) = (-x,0) := by
  rw [dark]
  simp [rotate]

theorem sharp [FiniteDimensional ℝ V] (a : V) :
    finrank ℝ (LinearMap.range (fderiv ℝ
      (residual (fun x : V => (rotate (π/2) (x,0)).1)
        (fun x => (rotate (π/2) (x,0)).2) (fun p => (rotate (π/2) p).1) a) a).toLinearMap)
      = finrank ℝ V := by
  have e : residual (fun x : V => (rotate (π/2) (x,0)).1)
        (fun x => (rotate (π/2) (x,0)).2) (fun p => (rotate (π/2) p).1) a =
      fun x => -x - -a := by
    funext x
    simp [residual, rotate]
  have d : HasFDerivAt (fun x : V => -x - -a) (-(ContinuousLinearMap.id ℝ V)) a :=
    (hasFDerivAt_id (𝕜 := ℝ) a).neg.sub_const (-a)
  rw [e, d.fderiv]
  apply LinearMap.finrank_range_of_inj
  intro x y v
  simpa using v

end
end DeepThought.ReturnDimension
