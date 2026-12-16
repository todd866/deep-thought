import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A smooth phase on a torus described by its transition functions on the plane.
Every lifted smooth loop admits its own smooth choice. A single continuous
choice on the plane satisfying both seam rules exists only at winding zero.
The quotient manifold and a classification of arbitrary bundles are not needed. -/

namespace DeepThought.TorusTwist
open Real
open scoped ContDiff
noncomputable section

/-- When the base point moves from (x,y) to (x+p,y+q), its circle-valued
phase is multiplied by this number. The vertical shift q has no effect. -/
def seam (n p : ℤ) (y : ℝ) : Circle := Circle.exp (2 * π * n * p * y)

theorem seam_smooth (n p : ℤ) : ContDiff ℝ ∞ (fun y => (seam n p y : ℂ)) := by
  simp only [seam, Circle.coe_exp]
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞
    (fun y : ℝ => 2 * π * (n : ℝ) * (p : ℝ) * y))

/-- Going round the corner in either order is consistent, even for nonzero n. -/
theorem seam_cocycle (n p q r : ℤ) (y : ℝ) :
    seam n (p+r) y = seam n r (y+q) * seam n p y := by
  unfold seam
  rw [← Circle.exp_add, Circle.exp_eq_exp]
  refine ⟨-(n*r*q), ?_⟩
  push_cast
  ring

/-- Along a lifted loop with horizontal winding p and vertical winding q, this
polynomial correction cancels the drift of its vertical coordinate. -/
def loopPhase (n p q : ℤ) (y : ℝ → ℝ) (t : ℝ) : Circle :=
  Circle.exp (2 * π * n * p * (t * y t - q * t * (t+1) / 2))

theorem loopPhase_smooth (n p q : ℤ) {y : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) :
    ContDiff ℝ ∞ (fun t => (loopPhase n p q y t : ℂ)) := by
  simp only [loopPhase, Circle.coe_exp]
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞
    (fun t : ℝ => 2 * π * (n : ℝ) * (p : ℝ) * (t * y t - q * t * (t+1) / 2)))

theorem loopPhase_step (n p q : ℤ) {y : ℝ → ℝ} (hy : ∀ t, y (t+1) = y t + q)
    (t : ℝ) :
    loopPhase n p q y (t+1) = seam n p (y t) * loopPhase n p q y t := by
  unfold loopPhase seam
  rw [hy, ← Circle.exp_add]
  congr 1
  ring

/-- The same local test succeeds separately along every smooth lifted loop.
Its horizontal coordinate enters the transition only through its winding p. -/
def PassesLoops (n : ℤ) : Prop :=
  ∀ (p q : ℤ) (y : ℝ → ℝ), ContDiff ℝ ∞ y → (∀ t, y (t+1) = y t + q) →
    ∃ g : ℝ → Circle, ContDiff ℝ ∞ (fun t => (g t : ℂ)) ∧
      ∀ t, g (t+1) = seam n p (y t) * g t

theorem passes_loops (n : ℤ) : PassesLoops n :=
  fun p q y smooth shift =>
    ⟨loopPhase n p q y, loopPhase_smooth n p q smooth, loopPhase_step n p q shift⟩

/-- A single continuous choice agreeing across both unit seams. -/
def Global (n : ℤ) : Prop :=
  ∃ f : ℝ × ℝ → Circle, Continuous f ∧
    (∀ x y : ℝ, f (x+1,y) = seam n 1 y * f (x,y)) ∧
    (∀ x y : ℝ, f (x,y+1) = f (x,y))

private theorem same_endpoints (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ t, Circle.exp (g t) = 1) : g 1 = g 0 :=
  Circle.isCoveringMap_exp.const_of_comp hg (fun a b => (h a).trans (h b).symm) 1 0

/-- A lifted phase difference across either seam, after accounting for the
specified transition, takes values in 2πℤ. Each such difference is constant.
The two routes around a square must have the same increment in ℝ. -/
theorem global_iff (n : ℤ) : Global n ↔ n = 0 := by
  constructor
  · rintro ⟨f, hf, hx, hy⟩
    obtain ⟨g, ⟨_, h⟩, _⟩ :=
      Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
        ⟨f, hf⟩ (0,0) (f (0,0)).val.arg (Circle.exp_arg _)
    have lift (x y : ℝ) : Circle.exp (g (x,y)) = f (x,y) := congrFun h (x,y)
    have left (y : ℝ) : f (1,y) = Circle.exp (2 * π * n * y) * f (0,y) := by
      simpa [seam] using hx 0 y
    have top (x : ℝ) : f (x,1) = f (x,0) := by simpa using hy x 0
    have horizontal := same_endpoints (fun y => g (1,y) - (2 * π * n * y + g (0,y)))
      (by fun_prop) (by
        intro y
        rw [Circle.exp_sub, Circle.exp_add, lift, lift, left, div_self'])
    have vertical := same_endpoints (fun x => g (x,1) - g (x,0))
      (by fun_prop) (by
        intro x
        rw [Circle.exp_sub, lift, lift, top, div_self'])
    have zero : 2 * π * (n : ℝ) = 0 := by linarith
    have hn : (n : ℝ) = 0 :=
      (mul_eq_zero.mp zero).resolve_left (ne_of_gt Real.two_pi_pos)
    exact_mod_cast hn
  · rintro rfl
    exact ⟨fun _ => 1, continuous_const, by simp [seam], by simp⟩

theorem loops_do_not_decide : PassesLoops 0 ∧ PassesLoops 1 ∧ Global 0 ∧ ¬ Global 1 :=
  ⟨passes_loops 0, passes_loops 1, (global_iff 0).mpr rfl, by simp [global_iff]⟩

/-! In higher dimensions allow an arbitrary rectangular matrix of mixed twists.
A single coordinate pair can then detect one matrix entry. -/
section Matrix
variable {I J : Type} [Fintype I] [Fintype J]

def mixed (a : I → J → ℤ) (p : I → ℤ) (y : J → ℝ) : Circle :=
  ∏ i, ∏ j, seam (a i j) (p i) (y j)

theorem mixed_smooth (a : I → J → ℤ) (p : I → ℤ) :
    ContDiff ℝ ∞ (fun y => (mixed a p y : ℂ)) := by
  change ContDiff ℝ ∞ (fun y : J → ℝ =>
    Circle.coeHom (∏ i, ∏ j, seam (a i j) (p i) (y j)))
  simp only [map_prod]
  apply contDiff_prod
  intro i _
  apply contDiff_prod
  intro j _
  exact (seam_smooth (a i j) (p i)).comp
    (by fun_prop : ContDiff ℝ ∞ (fun y : J → ℝ => y j))

theorem mixed_cocycle (a : I → J → ℤ) (p r : I → ℤ) (q : J → ℤ) (y : J → ℝ) :
    mixed a (p+r) y = mixed a r (fun j => y j + q j) * mixed a p y := by
  simp only [mixed, Pi.add_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  exact seam_cocycle _ _ _ _ _

theorem mixed_loops (a : I → J → ℤ) (p : I → ℤ) (q : J → ℤ) (y : J → ℝ → ℝ)
    (hs : ∀ j, ContDiff ℝ ∞ (y j)) (hy : ∀ j t, y j (t+1) = y j t + q j) :
    ∃ g : ℝ → Circle, ContDiff ℝ ∞ (fun t => (g t : ℂ)) ∧
      ∀ t, g (t+1) = mixed a p (fun j => y j t) * g t := by
  let f := fun i j => loopPhase (a i j) (p i) (q j) (y j)
  refine ⟨fun t => ∏ i, ∏ j, f i j t, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun t => Circle.coeHom (∏ i, ∏ j, f i j t))
    simp only [map_prod]
    apply contDiff_prod
    intro i _
    apply contDiff_prod
    intro j _
    exact loopPhase_smooth _ _ _ (hs j)
  · intro t
    simp only [mixed, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    exact loopPhase_step _ _ _ (hy j) t

def MixedGlobal (a : I → J → ℤ) : Prop :=
  ∃ f : (I → ℝ) × (J → ℝ) → Circle, Continuous f ∧
    ∀ (x : I → ℝ) (y : J → ℝ) (p : I → ℤ) (q : J → ℤ),
      f (fun i => x i + p i, fun j => y j + q j) = mixed a p y * f (x,y)

def axis {K α : Type} [DecidableEq K] [Zero α] (i : K) (x : α) : K → α :=
  fun j => if j = i then x else 0

private theorem axis_add {K : Type} [DecidableEq K] (i : K) (x : ℝ) :
    (fun k => axis i x k + ((axis (α := ℤ) i 1 k : ℤ) : ℝ)) = axis i (x+1) := by
  funext k
  by_cases h : k = i <;> simp [axis, h]

theorem sample [DecidableEq I] [DecidableEq J] (a : I → J → ℤ) (i : I) (j : J)
    (y : ℝ) : mixed a (axis i 1) (axis j y) = seam (a i j) 1 y := by
  unfold mixed
  rw [Finset.prod_eq_single i]
  · rw [Finset.prod_eq_single j]
    · simp [axis]
    · intro k _ hk
      simp [seam, axis, hk]
    · simp
  · intro k _ hk
    simp [seam, axis, hk]
  · simp

theorem mixed_global_iff (a : I → J → ℤ) : MixedGlobal a ↔ ∀ i j, a i j = 0 := by
  classical
  constructor
  · rintro ⟨f, hf, h⟩ i j
    apply (global_iff (a i j)).mp
    refine ⟨fun z => f (axis i z.1, axis j z.2), ?_, ?_, ?_⟩
    · apply hf.comp
      apply Continuous.prodMk <;> apply continuous_pi <;> intro k
      · by_cases hk : k = i <;> simp [axis, hk]
        exact continuous_fst
        exact continuous_const
      · by_cases hk : k = j <;> simp [axis, hk]
        exact continuous_snd
        exact continuous_const
    · intro x y
      dsimp only
      rw [← axis_add i x]
      simpa only [sample, Pi.zero_apply, Int.cast_zero, add_zero] using
        h (axis i x) (axis j y) (axis i 1) 0
    · intro x y
      have one : mixed a 0 (axis j y) = 1 := by simp [mixed, seam]
      dsimp only
      rw [← axis_add j y]
      simpa only [one, Pi.zero_apply, Int.cast_zero, add_zero, one_mul] using
        h (axis i x) (axis j y) 0 (axis j 1)
  · intro h
    exact ⟨fun _ => 1, continuous_const, by simp [mixed, seam, h]⟩

theorem mixed_sub (a b : I → J → ℤ) (p : I → ℤ) (y : J → ℝ) :
    mixed (a-b) p y = mixed a p y / mixed b p y := by
  simp only [mixed, Pi.sub_apply, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  simp only [seam, Int.cast_sub, ← Circle.exp_sub]
  congr 1
  ring

/-- A continuous phase change covering the identity on the base exists
between two such descriptions exactly when every twist entry matches. -/
theorem gauge_iff (a b : I → J → ℤ) :
    (∃ f : (I → ℝ) × (J → ℝ) → Circle, Continuous f ∧
      ∀ (x : I → ℝ) (y : J → ℝ) (p : I → ℤ) (q : J → ℤ),
        f (fun i => x i + p i, fun j => y j + q j) =
          mixed a p y / mixed b p y * f (x,y)) ↔ a = b := by
  simp only [← mixed_sub]
  change MixedGlobal (a-b) ↔ a = b
  rw [mixed_global_iff]
  simp only [Pi.sub_apply, sub_eq_zero, funext_iff]

end Matrix
end
end DeepThought.TorusTwist
