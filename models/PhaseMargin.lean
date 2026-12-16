import PhaseScan
import PhaseWeights

/-! Different winding classes force a pair of opposite readings during
the scan. No finite prefix or finite sample set has that power. -/
namespace DeepThought.PhaseMargin
open PhaseLift PhaseClass PhaseScan PhaseWeights Real Set Filter Topology
noncomputable section

theorem half : Circle.exp π = -1 := by
  apply Circle.ext
  simp [Circle.coe_exp,Complex.exp_pi_mul_I]

theorem avoid {X : Type} [TopologicalSpace X] {f g : C(X, Circle)}
    (safe : ∀ x, g x ≠ -f x) : f.Homotopic g := by
  let r : C(X, Circle) := ⟨fun x => g x / f x,by fun_prop⟩
  have good (x : X) : (r x : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨fun h => safe x ?_,Circle.coe_ne_zero _⟩
    have eq : g x / f x = -1 := by
      change r x = -1
      rw [← Circle.exp_arg (r x), h, half]
    rw [div_eq_iff_eq_mul] at eq
    simpa using eq
  have c : Continuous (fun x => Complex.arg (r x : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have base : ContinuousAt (fun y : X => (r y : ℂ)) x := by fun_prop
    exact ContinuousAt.comp (f := fun y : X => (r y : ℂ)) (x := x)
      (Complex.continuousAt_arg (good x)) base
  exact (logarithm f g).mpr ⟨⟨_,c⟩,fun x => Circle.exp_arg (r x)⟩

theorem opposite {f g : Sensor} (h : ¬ f.Homotopic g) :
    ∃ t ∈ Icc (0:ℝ) 1, g (scan t) = -f (scan t) := by
  by_contra! no
  refine h ((one_at_a_time _ _).mpr (fun i => avoid (fun z => ?_)))
  obtain ⟨t,ht,hit⟩ := visit i z
  have e := no t ht
  rw [hit] at e
  exact e

def dial (i : ℕ) : Sensor := ⟨fun z => z i,continuous_apply i⟩

theorem winds (i : ℕ) : degree (dial i) i = 1 := by
  have law : Lifts (dial i) ⟨fun x => x i,continuous_apply i⟩ := fun x => rfl
  have e := (measure law i).symm
  have v : (degree (dial i) i : ℝ)*(2*π) = 1 * (2*π) := by simpa [axis] using e
  exact_mod_cast mul_right_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) v

theorem still (i : ℕ) : degree (ContinuousMap.const Torus (1:Circle)) i = 0 := by
  have law : Lifts (ContinuousMap.const Torus (1:Circle)) (ContinuousMap.const Angles 0) :=
    fun _ => Circle.exp_zero
  have e := (measure law i).symm
  have v : (degree (ContinuousMap.const Torus (1:Circle)) i : ℝ)*(2*π) = 0 * (2*π) := by
    simpa using e
  exact_mod_cast mul_right_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) v

theorem distinct (i : ℕ) : ¬ (ContinuousMap.const Torus (1:Circle)).Homotopic (dial i) := by
  intro h
  have e := congrFun ((classify _ _).mp h) i
  rw [winds,still] at e
  contradiction

theorem initial_segment {T : ℝ} (h : T < 1) :
    ∃ N, ∀ i ≥ N, (∀ t ≤ T, dial i (scan t) = 1) ∧
      ¬ (ContinuousMap.const Torus (1:Circle)).Homotopic (dial i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (limit.eventually (lt_mem_nhds h))
  exact ⟨N,fun i hi => ⟨fun _ ht => quiet (.inl (ht.trans (hN i hi).le)),distinct i⟩⟩

theorem samples (S : Finset ℝ) :
    ∃ N, ∀ i ≥ N, (∀ t ∈ S, dial i (scan t) = 1) ∧
      ¬ (ContinuousMap.const Torus (1:Circle)).Homotopic (dial i) := by
  have h (t : ℝ) : ∀ᶠ i in atTop, dial i (scan t) = 1 := by
    rcases lt_or_ge t 1 with lo|hi
    · filter_upwards [limit.eventually (lt_mem_nhds lo)] with i h
      exact quiet (.inl (le_of_lt h))
    · exact Eventually.of_forall fun i => quiet (.inr ((before_end _).le.trans hi))
  have all : ∀ᶠ i in atTop, ∀ t ∈ S, dial i (scan t) = 1 :=
    (eventually_all_finset S).mpr (fun t _ => h t)
  exact eventually_atTop.1 (all.and (Eventually.of_forall distinct))

end
end DeepThought.PhaseMargin
