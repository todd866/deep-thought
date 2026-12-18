import QuarterReadout

namespace DeepThought.QuarterLift
open DeepThought.QuarterLoop DeepThought.QuarterReadout Real
noncomputable section
variable {c : ℝ}
local notation "T" => AddCircle (2 * π)
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def angle (hc : 0 < c) : C(X c,T) :=
  AddCircle.homeomorphCircle'.symm.toHomotopyEquiv.toFun.comp (read hc 1)

theorem bijective (hc : 0 < c) (cap : c ≤ 1/4) (A : X c) :
    Function.Bijective (FundamentalGroup.map (angle hc) A) := by
  obtain ⟨e,he⟩ := phaseModel hc cap
  let model := e.trans AddCircle.homeomorphCircle'.symm.toHomotopyEquiv
  have h : angle hc = model.toFun := by unfold angle; rw [← he]; rfl
  rw [h]
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv model
  let F := E.fullyFaithfulFunctor
  constructor
  · intro a b eq
    have p : E.functor.map a.asHom = E.functor.map b.asHom :=
      congrArg CategoryTheory.End.asHom eq
    exact congrArg CategoryTheory.End.of (F.map_injective p)
  · intro b
    let x := FundamentalGroupoid.mk A
    let y := E.functor.obj x
    let a : CategoryTheory.End y := b
    exact ⟨CategoryTheory.End.of (F.preimage a.asHom),
      congrArg CategoryTheory.End.of (F.map_preimage a.asHom)⟩

def turns (hc : 0 < c) (cap : c ≤ 1/4) (A : X c) :
    FundamentalGroup (X c) A ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective _ (bijective hc cap A)).trans
    (AddCircle.windingNumberIso (angle hc A))

theorem existsLift (hc : 0 < c) {A B : X c} (γ : Path A B) :
    ∃ f : C(unitInterval, ℝ), ∀ t, Circle.exp (f t) = read hc 1 (γ t) := by
  let p : ℝ → T := fun x => x
  have cov : IsCoveringMap p :=
    (AddCircle.isAddQuotientCoveringMap_coe (2*π)).isCoveringMap _ _
  let g : C(unitInterval,T) := ⟨fun t => angle hc (γ t),
    (angle hc).continuous.comp γ.continuous⟩
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (g 0)
  refine ⟨cov.liftPath g x hx.symm,?_⟩
  intro t
  have h := congrFun (cov.liftPath_lifts g x hx.symm) t
  exact (congrArg AddCircle.homeomorphCircle' h).trans
    (AddCircle.homeomorphCircle'.apply_symm_apply (read hc 1 (γ t)))

theorem signed (hc : 0 < c) (cap : c ≤ 1/4) {A : X c} (γ : Path A A)
    (f : C(unitInterval, ℝ)) (hf : ∀ t, Circle.exp (f t) = read hc 1 (γ t)) :
    ((turns hc cap A (.of (.mk γ))).toAdd : ℝ) = (f 1 - f 0)/(2*π) := by
  apply AddCircle.windingNumber_eq_div (γ.map (angle hc).continuous) f
  funext t
  apply AddCircle.homeomorphCircle'.injective
  exact (hf t).trans (AddCircle.homeomorphCircle'.apply_symm_apply (read hc 1 (γ t))).symm

open DeepThought.QuarterSpeed in
theorem coordinates (hc : 0 < c) (A : X c) (a : ℝ) (ha : Circle.exp a = read hc 1 A) :
    let r := ‖signal 1 A.val‖
    0 < r ∧ u A.val = r*cos a ∧ v A.val = r*sin a := by
  have ne : signal 1 A.val ≠ 0 := live hc A 1
  have pos := norm_pos_iff.mpr ne
  have e := congrArg (fun w : Circle => (w:ℂ)) ha
  change (Circle.exp a : ℂ) = signal 1 A.val / (‖signal 1 A.val‖:ℂ) at e
  rw [eq_div_iff (by exact_mod_cast pos.ne')] at e
  have z : (Circle.exp a : ℂ) * (‖signal 1 A.val‖:ℂ) =
      ↑(u A.val) + ↑(v A.val)*Complex.I := e.trans (measured _)
  rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] at z
  refine ⟨pos,?_,?_⟩
  · have p := congrArg Complex.re z
    simpa [-Complex.ofReal_cos,-Complex.ofReal_sin,mul_comm] using p.symm
  · have p := congrArg Complex.im z
    simpa [-Complex.ofReal_cos,-Complex.ofReal_sin,mul_comm] using p.symm

end
end DeepThought.QuarterLift
