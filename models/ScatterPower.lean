import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Total squared amplitude for a single centred coordinate of the
scattering update. The square left over in the finite balance measures
how far the current state is from the stationary response to its input. -/

namespace DeepThought.ScatterPower
open Finset

variable (x u : ℕ → ℝ) (step : ∀ n, x (n+1) = (3/5 : ℝ) * x n + (4/5 : ℝ) * u n)
include step

theorem prefix_balance (N : ℕ) :
    (∑ n ∈ range N, (x n)^2) + (5/2 : ℝ)*(x N)^2 +
      (3/5 : ℝ)*(∑ n ∈ range N, (x n - 2*u n)^2) =
    (5/2 : ℝ)*(x 0)^2 + 4*(∑ n ∈ range N, (u n)^2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, step]
    linarith

theorem prefix_bound (N : ℕ) :
    (∑ n ∈ range N, (x n)^2) + (5/2 : ℝ)*(x N)^2 ≤
    (5/2 : ℝ)*(x 0)^2 + 4*(∑ n ∈ range N, (u n)^2) := by
  rw [← prefix_balance x u step N]
  exact le_add_of_nonneg_right (by positivity)

private theorem uniform (hu : Summable (fun n => (u n)^2)) (N : ℕ) :
    (∑ n ∈ range N, (x n)^2) ≤ (5/2 : ℝ)*(x 0)^2 + 4*(∑' n, (u n)^2) := by
  have h := hu.sum_le_tsum (range N) (fun n _ => sq_nonneg (u n))
  linarith [prefix_bound x u step N, sq_nonneg (x N)]

/-- The reverse direction uses the two successive states to bound each
input. Both implications hold for arbitrary initial state. -/
theorem summable_iff :
    Summable (fun n => (x n)^2) ↔ Summable (fun n => (u n)^2) := by
  constructor
  · intro hx
    have next : Summable (fun n => (x (n+1))^2) := (summable_nat_add_iff 1).mpr hx
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg (u n)) ?_
      ((next.mul_left (25/8 : ℝ)).add (hx.mul_left (9/8 : ℝ)))
    intro n
    rw [step]
    linarith [sq_nonneg (3*x n + 2*u n)]
  · intro hu
    exact summable_of_sum_range_le (fun n => sq_nonneg (x n)) (uniform x u step hu)

/-- At infinite time the terminal state term vanishes. The remaining
square accounts exactly for the slack in the total bound. -/
theorem balance (hu : Summable (fun n => (u n)^2)) :
    (∑' n, (x n)^2) + (3/5 : ℝ)*(∑' n, (x n - 2*u n)^2) =
      (5/2 : ℝ)*(x 0)^2 + 4*(∑' n, (u n)^2) := by
  have hx := (summable_iff x u step).mpr hu
  have hd : Summable (fun n => (x n - 2*u n)^2) := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg (x n - 2*u n)) ?_
      ((hx.mul_left 2).add (hu.mul_left 8))
    intro n
    linarith [sq_nonneg (x n + 2*u n)]
  have left := (hx.hasSum.tendsto_sum_nat.add
    (hx.tendsto_atTop_zero.const_mul (5/2 : ℝ))).add
    (hd.hasSum.tendsto_sum_nat.const_mul (3/5 : ℝ))
  have right := (hu.hasSum.tendsto_sum_nat.const_mul 4).const_add ((5/2 : ℝ)*(x 0)^2)
  rw [mul_zero, add_zero] at left
  exact tendsto_nhds_unique (left.congr (prefix_balance x u step)) right

theorem bound (hu : Summable (fun n => (u n)^2)) :
    (∑' n, (x n)^2) ≤ (5/2 : ℝ)*(x 0)^2 + 4*(∑' n, (u n)^2) :=
  Real.tsum_le_of_sum_range_le (fun n => sq_nonneg (x n)) (uniform x u step hu)

end DeepThought.ScatterPower
