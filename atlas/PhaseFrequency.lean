import PhaseIncidence

namespace DeepThought.PhaseFrequency
open DeepThought.PhaseIncidence
noncomputable section
variable {V E : Type} [Fintype V] [Fintype E]
def mode (m : V → ℤ) (x : V → Circle) := ∏ v, x v ^ m v
variable (s t : E → V) (g : E → Circle)
def ratio (m : V → ℤ) := ∏ e, g e ^ (m (s e) - m (t e))

omit [Fintype V] in
theorem shift (m : V → ℤ) (c : ℤ) :
    ratio s t g (fun v => m v - c) = ratio s t g m := by
  simp [ratio]

def clean := ∀ m : V → ℤ, ratio s t g m = 1 → ∀ i j, m i = m j

theorem obstruction (a : V) (h : ¬ clean s t g) :
    ∃ m : V → ℤ, (∃ b, m b = 0) ∧ m a ≠ 0 ∧ ratio s t g m = 1 := by
  unfold clean at h
  push Not at h
  obtain ⟨m,hm,i,j,hij⟩ := h
  have hb : ∃ b, m a ≠ m b := by
    by_contra! e
    exact hij ((e i).symm.trans (e j))
  obtain ⟨b,hb⟩ := hb
  exact ⟨fun v => m v - m b,⟨b,sub_self _⟩,sub_ne_zero.mpr hb,(shift s t g m _).trans hm⟩

variable [DecidableEq V]

theorem localMode (a : V) (z : Circle) (m : V → ℤ) :
    mode m (point a z) = z ^ m a := by
  unfold mode
  rw [Finset.prod_eq_single a]
  · simp [point]
  · intro b _ h
    simp [point,Ne.symm h]
  · simp

theorem flowMode (m : V → ℤ) :
    mode m (flow s t g) = ratio s t g m := by
  simp only [mode,flow,← Finset.prod_zpow]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro e _
  simp only [div_zpow,Finset.prod_div_distrib,zpow_sub]
  exact congrArg₂ (· / ·) (localMode (s e) (g e) m) (localMode (t e) (g e) m)

def state (a : V) (z : Circle) (k : ℕ) (v : V) :=
  point a z v * (flow s t g v)^k

theorem evolution (a : V) (z : Circle) (m : V → ℤ) (k : ℕ) :
    mode m (state s t g a z k) = z ^ m a * ratio s t g m ^ k := by
  rw [← localMode a z m,← flowMode s t g m]
  simp only [mode,state,mul_zpow,Finset.prod_mul_distrib,← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  rw [← zpow_natCast,← zpow_mul,← zpow_natCast,← zpow_mul,mul_comm]

theorem finiteBound (a : V) (z : Circle) (m : V → ℤ) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, (mode m (state s t g a z k) : ℂ)‖ *
      ‖(ratio s t g m : ℂ) - 1‖ ≤ 2 := by
  simp only [evolution,Circle.coe_mul,Circle.coe_pow,← Finset.mul_sum,norm_mul,
    Circle.norm_coe,one_mul]
  rw [← norm_mul,geom_sum_mul]
  refine (norm_sub_le _ _).trans ?_
  simp [norm_pow]
  norm_num

theorem collective (a : V) (z : Circle) (k : ℕ) :
    ∏ v, state s t g a z k v = z := by
  simpa [mode,ratio] using evolution s t g a z (fun _ => 1) k

theorem boundedIff (a : V) (z : Circle) :
    clean s t g ↔ ∀ m : V → ℤ, (∃ b, m b = 0) → m ≠ 0 →
      ∃ C : ℝ, ∀ N : ℕ, ‖∑ k ∈ Finset.range N, (mode m (state s t g a z k) : ℂ)‖ ≤ C := by
  constructor
  · rintro h m ⟨b,hb⟩ hm
    have hr : (ratio s t g m : ℂ) ≠ 1 := by
      intro he
      have hr' : ratio s t g m = 1 := Subtype.ext he
      exact hm (funext fun i => (h m hr' i b).trans hb)
    refine ⟨2 / ‖(ratio s t g m : ℂ) - 1‖, fun N => ?_⟩
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hr))).mpr
      (finiteBound s t g a z m N)
  · intro h
    by_contra bad
    obtain ⟨m,hb,ha,hr⟩ := obstruction s t g a bad
    obtain ⟨C,hC⟩ := h m hb (fun e => ha (congrFun e a))
    obtain ⟨N,hN⟩ := exists_nat_gt C
    apply (not_le.mpr hN)
    simpa [evolution,hr,norm_mul] using hC N

omit [Fintype V] [DecidableEq V] in
theorem independentEnough (hc : ∀ i j, reaches s t i j)
    (hi : ∀ d : E → ℤ, (∏ e, g e ^ d e) = 1 → ∀ e, d e = 0) :
    clean s t g := by
  intro m h i j
  have he := hi (fun e => m (s e) - m (t e)) h
  apply hc i j (fun v => m i = m v) _ rfl
  intro e
  change m i = m (s e) ↔ m i = m (t e)
  rw [sub_eq_zero.mp (he e)]

omit [Fintype V] in
theorem twoSamples (a : V) (z : Circle) (k : ℕ) :
    state s t g a z k a /
      (state s t g a z (k+1) a / state s t g a z k a) ^ k = z := by
  have h : state s t g a z (k+1) a = state s t g a z k a * flow s t g a := by
    simp [state,pow_succ,mul_assoc]
  rw [h,mul_div_cancel_left]
  simp [state,point]

omit [Fintype V] in
theorem cycleOffset (p : Equiv.Perm E) (balanced : ∀ e, t e = s (p e))
    (u : Circle) (a : V) (z : Circle) :
    state s t (g * fun _ => u) a z = state s t g a z := by
  funext k v
  have h := congrFun (sharedRotation s t a 1 u p balanced) v
  simp [output,point] at h
  simp only [state,compose,h,mul_one]

omit [Fintype V] in
theorem unknownStart (a : V) (z : Circle) (d k : ℕ) :
    state s t g a z (d+k) a =
      state s t g a (z * flow s t g a ^ d) k a := by
  simp [state,point,pow_add,mul_assoc]

end
end DeepThought.PhaseFrequency
