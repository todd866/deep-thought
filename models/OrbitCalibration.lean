import OrbitResponse

/-! What a fixed set of calibration readings adds when an intervention
moves every admissible start outside the set of starts. -/
namespace DeepThought.OrbitCalibration
open Set Real PhaseLift PhaseCharacter OrbitResponse
noncomputable section

theorem pinned {h : Sensor} (law : Composes h) (a : Torus) {K S : Set Torus}
    (k : IsCompact K) (sep : Disjoint K ((fun z => a*z) '' K)) (s : IsClosed S) :
    (∀ f : Sensor, h.Homotopic f → EqOn f h S → ∃ z ∈ K, f (a*z) = h a * f z) ↔
    ∃ z ∈ K, z ∈ S ∧ a*z ∈ S := by
  constructor
  · intro force
    by_contra miss
    obtain ⟨f,hom,agree,change⟩ := prescribe law a k sep s miss (-(h a))
    obtain ⟨z,hz,eq⟩ := force f hom agree
    have same : -(h a) = h a := mul_right_cancel ((change z hz).symm.trans eq)
    have e := congrArg (fun w : Circle => (w:ℂ)) same
    change ((-(h a) : Circle):ℂ) = (h a:ℂ) at e
    rw [Circle.coe_neg] at e
    exact Circle.coe_ne_zero _ (neg_eq_self.mp e)
  · rintro ⟨z,hz,l,r⟩ f _ agree
    exact ⟨z,hz,by rw [agree r,agree l,law]⟩

/-- Agreement whenever either of the first two dials is neutral does not
fix the response from synchrony if a shift moves both by different amounts. -/
theorem synchrony {h : Sensor} (law : Composes h) {a : Torus}
    (first : a 0 ≠ 1) (second : a 1 ≠ 1) (split : a 0 ≠ a 1) :
    ∀ q : Circle, ∃ f : Sensor, h.Homotopic f ∧ (∀ z, z 0 = 1 ∨ z 1 = 1 → f z = h z) ∧
      ∀ z, z 0 = z 1 → f (a*z) = q * f z := by
  let K := {z : Torus | z 0 = z 1}
  let S := {z : Torus | z 0 = 1 ∨ z 1 = 1}
  have k : IsCompact K :=
    (isClosed_eq (continuous_apply 0) (continuous_apply 1)).isCompact
  have s : IsClosed S := (isClosed_eq (continuous_apply 0) continuous_const).union
    (isClosed_eq (continuous_apply 1) continuous_const)
  have disj : Disjoint K ((fun z => a*z) '' K) := by
    apply disjoint_left.mpr
    rintro _ hz ⟨x,hx,rfl⟩
    change a 0 * x 0 = a 1 * x 1 at hz
    rw [show x 0 = x 1 from hx] at hz
    exact split (mul_right_cancel hz)
  have miss : ¬ ∃ z ∈ K, z ∈ S ∧ a*z ∈ S := by
    rintro ⟨z,hz,p,q⟩
    change z 0 = z 1 at hz
    change z 0 = 1 ∨ z 1 = 1 at p
    change a 0 * z 0 = 1 ∨ a 1 * z 1 = 1 at q
    have atOne : z 1 = 1 := p.elim (hz.symm.trans ·) id
    rw [hz,atOne,mul_one,mul_one] at q
    exact q.elim first second
  intro q
  obtain ⟨f,hom,agree,response⟩ := prescribe law a k disj s miss q
  exact ⟨f,hom,fun _ hx => agree hx,response⟩

end
end DeepThought.OrbitCalibration
