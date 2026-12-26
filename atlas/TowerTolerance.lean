import Mathlib
namespace DeepThought.TowerTolerance
open Finset Real

-- Multiply the three-term AM-GM inequality by the two positive degrees.
theorem edge (u v a : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a) :
    3*a^2*u*v ≤ (u*v)^2 + a^3*(u+v) := by
  let s := √(u*v)
  have hs : s^2 = u*v := Real.sq_sqrt (by positivity)
  have pos : 0 ≤ s := Real.sqrt_nonneg _
  have e : 2*s ≤ u+v := by nlinarith [sq_nonneg (u-v)]
  have f : 0 ≤ s*(s-a)^2*(s+2*a) := by positivity
  have g : 3*a^2*s^2 ≤ (s^2)^2 + a^3*(u+v) := by
    nlinarith [mul_le_mul_of_nonneg_left e (pow_nonneg ha 3)]
  rw [hs] at g
  linarith

-- Supporting line of the cube at the retained total.
theorem tangent (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) :
    3*a*x ≤ 2*x*√x*√a + a^2 := by
  have sx := Real.sq_sqrt hx
  have sa := Real.sq_sqrt ha
  have h : 0 ≤ (√x - √a)^2 * (2*√x + √a) * √a := by positivity
  have h' : 3*(√a)^2*(√x)^2 ≤ 2*(√x)^2*√x*√a + (√a)^4 := by nlinarith
  rw [show (√a)^4 = ((√a)^2)^2 by ring, sa, sx] at h'
  exact h'

theorem aggregate {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (sw : ∑ i, w i = 1)
    (a : ℝ) (mean : ∑ i, w i * x i = a) :
    a^3 ≤ (Fintype.card ι : ℝ) * ∑ i, w i ^ 2 * x i ^ 3 := by
  have ha : 0 ≤ a := mean ▸ sum_nonneg fun i _ => mul_nonneg (hw i) (hx i)
  let y := fun i => w i * x i * √(x i)
  have h : ∑ i, (3*a)*(w i * x i) ≤ ∑ i, (2*√a*y i + a^2*w i) := by
    apply sum_le_sum
    intro i _
    dsimp [y]
    linarith [mul_le_mul_of_nonneg_left (tangent _ _ (hx i) ha) (hw i)]
  rw [← mul_sum, mean, sum_add_distrib, ← mul_sum, ← mul_sum, sw] at h
  have low : a*√a ≤ ∑ i, y i := by
    rcases ha.eq_or_lt with z|z
    · rw [← z]
      simp only [zero_mul]
      exact sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hw i) (hx i)) (sqrt_nonneg _)
    · apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr z)
      nlinarith [congrArg (fun u : ℝ => a*u) (Real.sq_sqrt ha)]
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1:ℝ)) y
  have sq (i : ι) : y i ^ 2 = w i ^ 2 * x i ^ 3 := by
    unfold y
    rw [mul_pow, Real.sq_sqrt (hx i)]
    ring
  calc
    a^3 = (a*√a)^2 := by rw [mul_pow, Real.sq_sqrt ha]; ring
    _ ≤ (∑ i, y i)^2 := pow_le_pow_left₀ (by positivity) low _
    _ ≤ _ := by simpa [sq] using cs
end DeepThought.TowerTolerance
