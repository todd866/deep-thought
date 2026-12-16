import OrbitPhase

/-! Prescribe an entire response on a compact set of starts while
preserving any calibration set with no fully calibrated pair. -/
namespace DeepThought.OrbitResponse
open Set PhaseLift PhaseClass PhaseCharacter OrbitPaint
noncomputable section

theorem normalise (a : Torus) {K S : Set Torus}
    (k : IsCompact K) (sep : Disjoint K ((fun z => a*z) '' K)) (s : IsClosed S)
    (miss : ¬ ∃ z ∈ K, z ∈ S ∧ a*z ∈ S) :
    ∃ u : C(Torus,ℝ), (∀ z ∈ S, u z = 0) ∧ ∀ z ∈ K, u (a*z) - u z = 1 := by
  let := TopologicalSpace.metrizableSpaceMetric Torus
  have b : IsCompact ((fun z => a*z) '' K) := k.image (by fun_prop)
  obtain ⟨p,_,one,zero⟩ := paint_spec k.isClosed b.isClosed sep
  let d : C(Torus,ℝ) := ⟨dset S,continuous_dset S⟩
  let w : C(Torus,ℝ) := ⟨dset K,continuous_dset K⟩
  let D : C(Torus,ℝ) := ⟨fun z => d z + d (a*z) + w z,by fun_prop⟩
  have vanish (z : Torus) : d z = 0 ↔ z ∈ S := dset_zero_iff s z
  have start (z : Torus) : w z = 0 ↔ z ∈ K := dset_zero_iff k.isClosed z
  have nz (z : Torus) : D z ≠ 0 := by
    intro h
    change d z + d (a*z) + w z = 0 at h
    have l : 0 ≤ d z := dset_nonneg _ _
    have r : 0 ≤ d (a*z) := dset_nonneg _ _
    have t : 0 ≤ w z := dset_nonneg _ _
    exact miss ⟨z,(start z).mp (by linarith),(vanish z).mp (by linarith),
      (vanish _).mp (by linarith)⟩
  let v : C(Torus,ℝ) := ⟨fun z => (D z)⁻¹,D.continuous.inv₀ nz⟩
  let u : C(Torus,ℝ) := ⟨fun z => d z * ((1-p z) * v (a⁻¹*z) - p z * v z),by fun_prop⟩
  refine ⟨u,fun z hz => ?_,fun z hz => ?_⟩
  · change d z * _ = 0
    exact mul_eq_zero_of_left ((vanish z).mpr hz) _
  change d (a*z) * ((1-p (a*z)) * v (a⁻¹*(a*z)) - p (a*z) * v (a*z)) -
    d z * ((1-p z) * v (a⁻¹*z) - p z * v z) = 1
  rw [(zero (a*z)).mpr ⟨z,hz,rfl⟩,(one z).mpr hz,inv_mul_cancel_left]
  have dz : D z = d z + d (a*z) := by
    change d z + d (a*z) + w z = _
    rw [(start z).mpr hz,add_zero]
  have e : (d z + d (a*z)) * v z = 1 := dz ▸ (mul_inv_cancel₀ (nz z) : D z * v z = 1)
  linarith

theorem prescribe {h : Sensor} (law : Composes h) (a : Torus) {K S : Set Torus}
    (k : IsCompact K) (sep : Disjoint K ((fun z => a*z) '' K)) (s : IsClosed S)
    (miss : ¬ ∃ z ∈ K, z ∈ S ∧ a*z ∈ S) (q : Circle) :
    ∃ f : Sensor, h.Homotopic f ∧ EqOn f h S ∧ ∀ z ∈ K, f (a*z) = q * f z := by
  obtain ⟨u,fix,step⟩ := normalise a k sep s miss
  obtain ⟨t,ht⟩ := Circle.exp_surjective (q / h a)
  let v : C(Torus,ℝ) := ⟨fun z => t * u z,by fun_prop⟩
  let f : Sensor := ⟨fun z => Circle.exp (v z) * h z,by fun_prop⟩
  refine ⟨f,(logarithm h f).mpr ⟨v,fun _ => (div_eq_iff_eq_mul.mpr rfl).symm⟩,?_,?_⟩
  · intro x hx
    change Circle.exp (t * u x) * h x = h x
    rw [fix x hx,mul_zero,Circle.exp_zero,one_mul]
  intro z hz
  have plus : v (a*z) = t + v z := by
    change t * u (a*z) = t + t * u z
    rw [sub_eq_iff_eq_add.mp (step z hz),mul_add,mul_one]
  change Circle.exp (v (a*z)) * h (a*z) = q * (Circle.exp (v z) * h z)
  rw [plus,Circle.exp_add,ht,law,mul_mul_mul_comm,div_mul_cancel]

end
end DeepThought.OrbitResponse
