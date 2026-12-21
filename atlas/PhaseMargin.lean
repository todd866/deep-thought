import PhaseTransfer
namespace DeepThought.PhaseMargin
open DeepThought.PhaseProbes
noncomputable section

abbrev Domain := unitInterval × Circle

theorem margin (V : C(Domain,ℂ)) (init : ∀ z, V (0,z) = V (0,1))
    (live : ∀ p, V p ≠ 0) :
    ∃ z : Circle, ‖V (1,z) - (z:ℂ)‖ = 1 + ‖V (1,z)‖ := by
  have nz (p) : (‖V p‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (live p)
  let H : C(Domain,Circle) :=
    ⟨fun p => ⟨V p / (‖V p‖ : ℂ), by
      change dist (V p / (‖V p‖ : ℂ)) 0 = 1
      rw [dist_zero_right,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr (live p))]⟩,
      by apply Continuous.subtype_mk; exact V.continuous.div (Complex.continuous_ofReal.comp V.continuous.norm) nz⟩
  have h0 (z : Circle) : H (0,z) = H (0,1) := by
    apply Subtype.ext
    change V (0,z) / (‖V (0,z)‖ : ℂ) = V (0,1) / (‖V (0,1)‖ : ℂ)
    rw [init z]
  obtain ⟨z,e⟩ := worst H h0
  have q : V (1,z) / (‖V (1,z)‖ : ℂ) = -(z:ℂ) := congrArg Subtype.val e
  have r : V (1,z) - (z:ℂ) = -(z:ℂ) * ((1+‖V (1,z)‖ : ℝ) : ℂ) := by
    push_cast
    linear_combination (div_eq_iff (nz (1,z))).mp q
  refine ⟨z,?_⟩
  rw [r,norm_mul,norm_neg,Circle.norm_coe,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem alternative (A B : C(Domain,ℂ))
    (init : ∀ z, A (0,z) - B (0,z) = A (0,1) - B (0,1)) :
    (∃ p, A p = B p) ∨ ∃ z : Circle,
      1 + ‖A (1,z) - B (1,z)‖ / 2 ≤
      max ‖A (1,z) - (z:ℂ)‖ ‖B (1,z) + (z:ℂ)‖ := by
  by_cases e : ∃ p, A p = B p
  · exact .inl e
  push Not at e
  let V : C(Domain,ℂ) := ⟨fun p => (A p - B p)/2,by fun_prop⟩
  obtain ⟨z,h⟩ := margin V (by intro z; simp only [V,ContinuousMap.coe_mk,init z])
    (fun p => div_ne_zero (sub_ne_zero.mpr (e p)) (by norm_num))
  have q : V (1,z) - (z:ℂ) = ((A (1,z) - z) - (B (1,z) + z))/2 := by
    simp only [V,ContinuousMap.coe_mk]; ring
  rw [q] at h
  simp only [V,ContinuousMap.coe_mk,norm_div,Complex.norm_ofNat] at h
  refine .inr ⟨z,?_⟩
  have t := norm_sub_le (A (1,z) - z) (B (1,z) + z)
  linarith [le_max_left ‖A (1,z) - z‖ ‖B (1,z) + z‖,
    le_max_right ‖A (1,z) - z‖ ‖B (1,z) + z‖]
theorem robust (A B : C(Domain,ℂ))
    (init : ∀ z, A (0,z) - B (0,z) = A (0,1) - B (0,1))
    (acc : ∀ z : Circle, ‖A (1,z) - (z:ℂ)‖ ≤ 1 ∧ ‖B (1,z) + (z:ℂ)‖ ≤ 1) :
    ∃ p, A p = B p := by
  rcases alternative A B init with h|⟨z,h⟩
  · exact h
  have q := h.trans (max_le (acc z).1 (acc z).2)
  exact ⟨(1,z),sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))⟩

def scale (r : ℝ) (p : Domain) : ℝ := 1 - (p.1:ℝ)*(1-r)
theorem bounds (r : ℝ) (hr : r ∈ Set.Ioc (0:ℝ) 1) (p : Domain) :
    r ≤ scale r p ∧ scale r p ≤ 1 := by
  unfold scale
  constructor <;> nlinarith [p.1.property.1,p.1.property.2,hr.2]

theorem sharp (r : ℝ) (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    ∃ V : C(Domain,ℂ), (∀ z, V (0,z) = 1) ∧ (∀ p, r ≤ ‖V p‖) ∧
      (∀ z : Circle, ‖V (1,z) - (z:ℂ)‖ ≤ 1 + r) ∧ ‖V (1,-1) - ((-1:Circle):ℂ)‖ = 1 + r := by
  let V : C(Domain,ℂ) := ⟨fun p => scale r p,by unfold scale; fun_prop⟩
  have fin (z : Circle) : V (1,z) = (r:ℂ) := by simp [V,scale]
  refine ⟨V,by simp [V,scale],?_,?_,?_⟩
  · intro p
    change r ≤ ‖(scale r p:ℂ)‖
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr.1.trans_le (bounds r hr p).1)]
    exact (bounds r hr p).1
  · intro z
    rw [fin]
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1,Circle.norm_coe,add_comm]
  · rw [fin,Circle.coe_neg,Circle.coe_one,sub_neg_eq_add,← Complex.ofReal_one,
      ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hr.1]),add_comm]

open DeepThought.PhaseProgram DeepThought.PhaseTransfer
def liftGate (r : ℝ) (p : Domain) :=
  mix (scale r p) (Real.sqrt (1 - scale r p ^ 2))

theorem liftPath (r : ℝ) (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    Continuous (fun q : Domain × Pair => liftGate r q.1 q.2) ∧
    (∀ z v, liftGate r (0,z) v = v) ∧
    (∀ p x, (liftGate r p (x,0)).1 = (scale r p:ℂ)*x) ∧
    ∀ p, Function.Bijective (liftGate r p) ∧
      ∀ u v, power (liftGate r p u - liftGate r p v) = power (u-v) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold liftGate mix scale; fun_prop
  · intro z v; simp [liftGate,mix,scale]
  · intro p x; simp [liftGate,mix]
  intro p
  have h := bounds r hr p
  have sq : 0 ≤ 1 - scale r p ^ 2 := by nlinarith [h.2,hr.1.trans_le h.1]
  let c : ℂ := scale r p
  let b := Real.sqrt (1 - scale r p ^ 2)
  have e : Complex.normSq c + b^2 = 1 := by
    unfold c b
    rw [Complex.normSq_ofReal,Real.sq_sqrt sq]; ring
  constructor
  · have l : Function.LeftInverse (mix (starRingEnd ℂ c) (-b)) (liftGate r p) := reverse c b e
    have k : Function.RightInverse (mix (starRingEnd ℂ c) (-b)) (liftGate r p) := by
      intro v
      have f : Complex.normSq (starRingEnd ℂ c) + (-b)^2 = 1 := by simpa using e
      have g := reverse _ _ f v
      rw [starRingEnd_self_apply,neg_neg] at g
      exact g
    exact ⟨l.injective,k.surjective⟩
  · intro u v
    have f : liftGate r p u - liftGate r p v = liftGate r p (u-v) := by
      apply Prod.ext <;> simp [liftGate,mix,mul_sub] <;> ring
    rw [f]
    exact preserve c b e _
end
end DeepThought.PhaseMargin
