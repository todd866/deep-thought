import PairedLoop

namespace DeepThought.MixedProbe
open ScalarResponse PulseReturn ContinuousPulse CosineWindow PulseNoise ThreeSite PairedLoop
noncomputable section

def input (c d : ℝ) (j : Fin 2) := c * drive 1 j + d * drive (-1) j

theorem budget (c d : ℝ) :
    input c d 0 ^ 2 + input c d 1 ^ 2 = 2*(c^2+d^2) := by
  norm_num [input,drive]
  ring

theorem blend (c d : ℝ) (f g : ℝ → ℝ) (n : ℕ) (t : ℝ)
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    iteratedDeriv n ((fun x => c*f x) + (fun x => d*g x)) t =
      c*iteratedDeriv n f t + d*iteratedDeriv n g t := by
  rw [iteratedDeriv_add (contDiffAt_const.mul hf) (contDiffAt_const.mul hg),
    iteratedDeriv_const_mul c hf, iteratedDeriv_const_mul d hg]

def mix {r : ℝ} (M : Run r (drive (-1)))
    (reg : ∀ i t, ContDiffAt ℝ 2 (M.q i) t) (c d : ℝ) : Run r (input c d) where
  q := fun i => (fun t => c*(same r).q i t) + (fun t => d*M.q i t)
  smooth := fun i => (contDiffAt_const.mul ((same r).smooth i)).add
    (contDiffAt_const.mul (M.smooth i))
  start := by
    intro i
    simp only [Pi.add_apply, (same r).start, M.start, launch, input]
    split <;> simp
  rest := by
    intro i
    rw [blend _ _ _ _ _ _ (((same r).smooth i).of_le (by norm_num))
      ((M.smooth i).of_le (by norm_num)), (same r).rest, M.rest]
    ring
  ode := by
    intro i
    funext t
    have h : ContDiffAt ℝ 2 ((same r).q i) t := by
      simp only [same,paired,orbit]; unfold mode wave
      fun_prop
    rw [blend _ _ _ _ _ _ h (reg i t), (same r).ode, M.ode]
    simp only [act,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring

def mp := mix oppositeP (by
  intro i t
  simp only [oppositeP,paired,orbit]; unfold mode wave
  fun_prop)
def mm := mix oppositeM (by
  intro i t
  simp only [oppositeM,paired,orbit]; unfold mode wave
  fun_prop)

def common (t : ℝ) := (wave 2 t - wave (7/2) t)/3

theorem gap (c d t : ℝ) :
    intensity (mp c d) 0 t - intensity (mm c d) 0 t =
    2*c*d*common t*(plus t + minusAmp t) + d^2*(plus t^2 - minusAmp t^2) := by
  simp [intensity,mp,mm,mix,oppositeP,oppositeM,same,paired,orbit,mode,drive,common,plus,minusAmp]
  ring

theorem early_pure {ι : Type*} (t : ι → ℝ) (window : ∀ i, 0 ≤ t i ∧ t i ≤ 1/20) :
    Ambiguous (fun i => intensity (mp 0 1) 0 (t i))
      (fun i => intensity (mm 0 1) 0 (t i)) (1/100000000) := by
  apply (midpoint _ _ _).mpr
  intro i
  rw [gap]
  simp only [mul_zero, zero_mul, zero_add, one_pow, one_mul]
  exact early_gap _ (window i).1 (window i).2

theorem equal_budget :
    input (4/5) (3/5) 0 ^ 2 + input (4/5) (3/5) 1 ^ 2 =
      input 0 1 0 ^ 2 + input 0 1 1 ^ 2 := by
  rw [budget,budget]
  norm_num

theorem mixed_gap :
    2*(6/10000000) < intensity (mp (4/5) (3/5)) 0 (1/20) -
      intensity (mm (4/5) (3/5)) 0 (1/20) := by
  have h (k : ℝ) (a : 0 ≤ k) (b : k ≤ 5) :=
    abs_le.mp (coarse k (1/20) a b (by norm_num) le_rfl)
  have z : 3/5000 ≤ common (1/20) := by
    unfold common
    linarith [(h 2 (by norm_num) (by norm_num)).1, (h (7/2) (by norm_num) (by norm_num)).2]
  have y : 3/1250 ≤ plus (1/20) + minusAmp (1/20) := by
    unfold plus minusAmp
    linarith [(h 1 (by norm_num) (by norm_num)).1, (h 4 (by norm_num) (by norm_num)).2,
      (h 2 (by norm_num) (by norm_num)).1, (h 5 (by norm_num) (by norm_num)).2]
  have e := (abs_le.mp (early_gap (1/20) (by norm_num) le_rfl)).1
  rw [gap]
  linarith only [e, mul_le_mul z y (by norm_num) (by linarith only [z])]

theorem mixed_visible {ι : Type*} (t : ι → ℝ) (i : ι) (sample : t i = 1/20) :
    ¬ Ambiguous (fun j => intensity (mp (4/5) (3/5)) 0 (t j))
      (fun j => intensity (mm (4/5) (3/5)) 0 (t j)) (6/10000000) := by
  intro h
  have e := (midpoint _ _ _).mp h i
  rw [sample] at e
  exact mixed_gap.not_ge (abs_le.mp e).2

end
end DeepThought.MixedProbe
