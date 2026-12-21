import Mathlib
namespace DeepThought.LagDefect
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]

def step {S : Type} [Fintype S] (K : S → S → ℝ) (f : S → ℝ) (x : S) :=
  ∑ y, K x y * f y

def dotW (w f g : X → ℝ) := ∑ x, w x * f x * g x
def hit (z : Y) (y : Y) : ℝ := if y = z then 1 else 0

variable {w : X → ℝ} {K : X → X → ℝ} {obs : X → Y} {Q : Y → Y → ℝ}

def Reversible (w : X → ℝ) (K : X → X → ℝ) :=
  ∀ x y, w x * K x y = w y * K y x

def Fit (w : X → ℝ) (K : X → X → ℝ) (obs : X → Y) (Q : Y → Y → ℝ) :=
  ∀ f g : Y → ℝ, dotW w (f ∘ obs) (step K (g ∘ obs)) =
    dotW w (f ∘ obs) (step Q g ∘ obs)

def gap (w : X → ℝ) (K : X → X → ℝ) (obs : X → Y) (Q : Y → Y → ℝ) (f : Y → ℝ) :=
  dotW w (f ∘ obs) (step K (step K (f ∘ obs))) -
  dotW w (f ∘ obs) (step Q (step Q f) ∘ obs)

theorem adjoint (rev : Reversible w K) (f g : X → ℝ) :
    dotW w f (step K g) = dotW w (step K f) g := by
  simp only [dotW,step,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  linear_combination f x * g y * rev x y

theorem swap (w f g : X → ℝ) : dotW w f g = dotW w g f := by
  unfold dotW
  apply Finset.sum_congr rfl
  intros
  ring

omit [DecidableEq Y] in
theorem identity (rev : Reversible w K) (fit : Fit w K obs Q) (f : Y → ℝ) :
    gap w K obs Q f =
    ∑ x, w x * (step K (f ∘ obs) x - step Q f (obs x))^2 := by
  rw [gap,adjoint rev,← fit f (step Q f),adjoint rev (f ∘ obs) (step Q f ∘ obs),swap w (step K (f ∘ obs)) (step Q f ∘ obs),fit]
  have cross := fit (step Q f) f
  unfold dotW at *
  rw [← Finset.sum_sub_distrib]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  have eq := sub_eq_zero.mpr cross
  rw [← Finset.sum_sub_distrib] at eq
  rw [← mul_zero (2:ℝ),← eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Function.comp_apply]
  ring

omit [DecidableEq Y] in
theorem zero (pos : ∀ x, 0 < w x) (rev : Reversible w K) (fit : Fit w K obs Q)
    (f : Y → ℝ) : gap w K obs Q f = 0 ↔ step K (f ∘ obs) = step Q f ∘ obs := by
  rw [identity rev fit,Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (pos x).le (sq_nonneg _))]
  simp [funext_iff,(pos _).ne',sub_eq_zero]

omit [DecidableEq Y] in
theorem stateBound (pos : ∀ x, 0 < w x) (rev : Reversible w K) (fit : Fit w K obs Q)
    (f : Y → ℝ) (x : X) :
    w x * (step K (f ∘ obs) x - step Q f (obs x))^2 ≤ gap w K obs Q f := by
  rw [identity rev fit]
  exact Finset.single_le_sum (f := fun y => w y * (step K (f ∘ obs) y - step Q f (obs y))^2)
    (fun y _ => mul_nonneg (pos y).le (sq_nonneg _)) (Finset.mem_univ x)

theorem allSteps (pos : ∀ x, 0 < w x) (rev : Reversible w K) (fit : Fit w K obs Q)
    (tests : ∀ z, gap w K obs Q (hit z) = 0) (f : Y → ℝ) (n : ℕ) :
    (step K)^[n] (f ∘ obs) = (step Q)^[n] f ∘ obs := by
  have commute (g : Y → ℝ) : step K (g ∘ obs) = step Q g ∘ obs := by
    funext x
    have a (z : Y) := congrFun ((zero pos rev fit (hit z)).mp (tests z)) x
    simp [step,hit] at a
    change step K (g ∘ obs) x = ∑ z, Q (obs x) z * g z
    simp_rw [← a]
    simp only [step,Function.comp_apply,Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset Y))]
    simp
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,commute]

abbrev Bits := Bool × Bool × Bool
def rotate (x : Bits) : Bits := (x.2.1,x.2.2,x.1)
def cycleK (x y : Bits) : ℝ := if y = rotate x then 1 else 0
def fair (_ _ : Bool) : ℝ := 1/2
def uniform (_ : Bits) : ℝ := 1/8
def first (x : Bits) := x.1

theorem inverse (x : Bits) : rotate (rotate (rotate x)) = x := rfl

theorem noBalance : ¬ Reversible uniform cycleK := by
  intro h
  have u := h (true,false,false) (false,false,true)
  norm_num [uniform,cycleK,rotate] at u

theorem rotates (g : Bits → ℝ) (x : Bits) : step cycleK g x = g (rotate x) := by
  simp [step,cycleK]

theorem fitCycle : Fit uniform cycleK first fair := by
  intro f g
  simp only [dotW,rotates,Function.comp_apply]
  simp [step,uniform,first,rotate,fair,Fintype.sum_prod_type]
  ring

theorem fitTwo (f g : Bool → ℝ) :
    dotW uniform (f ∘ first) (step cycleK (step cycleK (g ∘ first))) =
    dotW uniform (f ∘ first) (step fair (step fair g) ∘ first) := by
  simp only [dotW,rotates,Function.comp_apply]
  simp [step,uniform,first,rotate,fair,Fintype.sum_prod_type]
  ring

theorem blindTwo (f : Bool → ℝ) : gap uniform cycleK first fair f = 0 := by
  simp only [gap,dotW,rotates,Function.comp_apply]
  simp [step,uniform,first,rotate,fair,Fintype.sum_prod_type]
  ring

theorem returnsThree :
    dotW uniform (hit true ∘ first) ((step cycleK)^[3] (hit true ∘ first)) = 1/2 ∧
    dotW uniform (hit true ∘ first) ((step fair)^[3] (hit true) ∘ first) = 1/4 := by
  simp only [dotW,Function.iterate_succ_apply',Function.iterate_zero_apply,rotates,Function.comp_apply]
  norm_num [step,uniform,first,rotate,fair,hit,Fintype.sum_prod_type]
end
end DeepThought.LagDefect
