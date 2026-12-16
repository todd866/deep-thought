import OrbitCriterion
import PhaseForce
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Restrict allowed starts without restricting the intervened state.
Scalar collisions are exactly the responses forced by a winding class. -/
namespace DeepThought.OrbitPhase
open Real PhaseLift PhaseClass PhaseCharacter OrbitStay OrbitCriterion
noncomputable section

def Forced (h : Sensor) (a : Torus) (K : Set Torus) :=
  ∀ f : Sensor, h.Homotopic f → ∃ z ∈ K, f (a*z) = h a * f z

theorem unwrap (x : ℝ) : (Circle.exp (arctan x) : ℂ).arg = arctan x :=
  Circle.arg_exp (by linarith [neg_pi_div_two_lt_arctan x,pi_pos])
    (by linarith [arctan_lt_pi_div_two x,pi_pos])

/-- Turn a real test into a phase perturbation without introducing wraps. -/
theorem perturb {h : Sensor} (law : Composes h) (u : C(Torus,ℝ)) :
    ∃ f : Sensor, h.Homotopic f ∧ (∀ z, u z = 0 → f z = h z) ∧
      ∀ a z, f (a*z) = h a * f z → u (a*z) = u z := by
  let v : C(Torus,ℝ) := ⟨fun x => arctan (u x),continuous_arctan.comp u.continuous⟩
  let f : Sensor := ⟨fun x => Circle.exp (v x) * h x,by fun_prop⟩
  have hom : h.Homotopic f := (logarithm h f).mpr
    ⟨v,fun x => (div_eq_iff_eq_mul.mpr rfl).symm⟩
  refine ⟨f,hom,?_,?_⟩
  · intro x hx
    change Circle.exp (arctan (u x)) * h x = h x
    rw [hx,arctan_zero,Circle.exp_zero,one_mul]
  intro a z eq
  change Circle.exp (v (a*z)) * h (a*z) = h a * (Circle.exp (v z) * h z) at eq
  rw [law,mul_left_comm (h a)] at eq
  have e : Circle.exp (arctan (u (a*z))) = Circle.exp (arctan (u z)) := mul_right_cancel eq
  apply arctan_strictMono.injective
  rw [← unwrap (u (a*z)),e,unwrap]

theorem reduction {h : Sensor} (law : Composes h) (a : Torus) (K : Set Torus) :
    Forced h a K ↔ Compelled (fun z => a*z) K := by
  constructor
  · intro forced u
    obtain ⟨f,hom,_,test⟩ := perturb law u
    obtain ⟨z,hz,eq⟩ := forced f hom
    exact ⟨z,hz,test a z eq⟩
  · intro force f hom
    obtain ⟨u,e⟩ := (logarithm h f).mp hom
    obtain ⟨z,hz,eq⟩ := force u
    have equal := congrArg Circle.exp eq
    rw [e,e,law,div_eq_iff_eq_mul] at equal
    refine ⟨z,hz,?_⟩
    rw [equal,mul_left_comm,div_mul_cancel]

theorem classification {h : Sensor} (law : Composes h) (a : Torus)
    {K : Set Torus} (k : IsCompact K) :
    Forced h a K ↔ Unsplit (fun z => a*z) K :=
  (reduction law a K).trans (criterion (by fun_prop) k)

theorem reversal {h : Sensor} (law : Composes h) {a : Torus} (flip : h a = -1)
    {K : Set Torus} (k : IsCompact K) (joined : IsPreconnected K) :
    (∀ f : Sensor, h.Homotopic f → ∃ z ∈ K, f (a*z) = -f z) ↔
    Holds (fun z => a*z) K := by
  have res := (reduction law a K).trans (connected (by fun_prop) k joined)
  simpa only [Forced,flip,neg_one_mul] using res

end
end DeepThought.OrbitPhase
