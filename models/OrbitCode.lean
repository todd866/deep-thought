import OrbitPhase

/-! An exact finite fit can coexist with worst-case reconstruction error
one on the unit circle. The decoder need not be continuous. -/
namespace DeepThought.OrbitCode
open Set Function OrbitStay OrbitCriterion
noncomputable section

def project (r : ℝ) : C(Circle,ℝ) :=
  ⟨fun z => (z:ℂ).re + r * (z:ℂ).im, by fun_prop⟩

theorem finite_fit {S : Set Circle} (s : S.Finite) :
    ∃ r : ℝ, ∃ read : ℝ → Circle, ∀ z ∈ S, read (project r z) = z := by
  let bad := fun p : Circle × Circle =>
    ((p.2:ℂ).re - (p.1:ℂ).re) / ((p.1:ℂ).im - (p.2:ℂ).im)
  obtain ⟨r,avoid⟩ := ((s.prod s).image bad).exists_notMem
  have ok : InjOn (project r) S := by
    intro x hx y hy eq
    change (x:ℂ).re + r * (x:ℂ).im = (y:ℂ).re + r * (y:ℂ).im at eq
    by_cases h : (x:ℂ).im = (y:ℂ).im
    · rw [h] at eq
      exact Circle.coe_injective (Complex.ext (add_right_cancel eq) h)
    exfalso
    apply avoid
    refine ⟨(x,y),⟨hx,hy⟩,?_⟩
    exact (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith)
  exact ⟨r,invFunOn (project r) S,fun _ hz => ok.leftInvOn_invFunOn hz⟩

theorem opposite (z : Circle) : dist (z:ℂ) ((-z : Circle):ℂ) = 2 := by
  rw [dist_eq_norm,Circle.coe_neg,sub_neg_eq_add,← two_mul,norm_mul,Circle.norm_coe]
  simp

/-- Both members of each admissible pair must be recoverable from the same channel. -/
theorem loss {K : Set Circle} (forced : Compelled (fun z => -z) K)
    (u : C(Circle,ℝ)) (read : ℝ → ℂ) :
    ∃ z ∈ K, 1 ≤ dist (z:ℂ) (read (u z)) ∨
      1 ≤ dist ((-z : Circle):ℂ) (read (u (-z))) := by
  obtain ⟨z,hz,e⟩ := forced u
  refine ⟨z,hz,?_⟩
  have tri := dist_triangle (z:ℂ) (read (u z)) ((-z : Circle):ℂ)
  rw [opposite, dist_comm (read (u z))] at tri
  rw [e]
  by_contra! small
  linarith [small.1,small.2]

theorem worst (u : C(Circle,ℝ)) (read : ℝ → ℂ) :
    ∃ z : Circle, 1 ≤ dist (z:ℂ) (read (u z)) := by
  have force : Compelled (fun z : Circle => -z) univ :=
    (connected continuous_neg isCompact_univ isPreconnected_univ).mpr
      ⟨1, fun n => mem_univ _⟩
  obtain ⟨z,_,a|b⟩ := loss force u read
  · exact ⟨z,a⟩
  · exact ⟨-z,b⟩

/-- A dense finite test with bounded input noise can expose the obstruction.
The modulus only has to hold near the test set, at this one scale. -/
theorem noisy {S : Set Circle} {ε η : ℝ}
    (cover : ∀ z : Circle, ∃ x ∈ S, dist (z:ℂ) (x:ℂ) ≤ ε)
    (u : C(Circle,ℝ))
    (modulus : ∀ z : Circle, ∀ x ∈ S, dist (z:ℂ) (x:ℂ) ≤ ε → dist (u z) (u x) ≤ η)
    (read : ℝ → ℂ) :
    ∃ x ∈ S, ∃ r : ℝ, dist r (u x) ≤ η ∧ 1 - ε ≤ dist (x:ℂ) (read r) := by
  obtain ⟨z,hz⟩ := worst u read
  obtain ⟨x,hx,near⟩ := cover z
  refine ⟨x,hx,u z,modulus z x hx near,?_⟩
  linarith [dist_triangle (z:ℂ) (x:ℂ) (read (u z))]

theorem sharp : ∃ read : ℝ → ℂ, ∀ u : C(Circle,ℝ), ∀ z : Circle,
    dist (z:ℂ) (read (u z)) = 1 := by
  exact ⟨fun _ => 0, fun _ z => (dist_zero_right _).trans (Circle.norm_coe z)⟩

theorem exact_pair : ∃ u : C(Circle,ℝ × ℝ), ∃ read : ℝ × ℝ → ℂ,
    ∀ z : Circle, read (u z) = (z:ℂ) :=
  ⟨⟨fun z => ((z:ℂ).re,(z:ℂ).im),by fun_prop⟩,
    fun p => ⟨p.1,p.2⟩,fun _ => rfl⟩

end
end DeepThought.OrbitCode
