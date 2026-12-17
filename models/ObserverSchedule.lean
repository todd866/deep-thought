import ObserverOverlap
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace DeepThought.ObserverSchedule

-- Probability of two firings at detector radii r,s before faults.
def pair (x r s : ℝ) := (1 - ObserverDither.quiet x r) * (1 - ObserverDither.quiet x s)

theorem ordering :
    pair 1 3 3 ≤ 25/27 * pair 1 1 9 ∧ pair 1 3 3 ≤ 25/27 * pair 1 1 4 ∧
    pair 2 1 9 ≤ 25/27 * pair 2 3 3 ∧ pair 2 3 3 ≤ 25/27 * pair 2 1 4 ∧
    pair 3 1 9 ≤ 25/27 * pair 3 3 3 ∧ pair 3 1 4 ≤ 25/27 * pair 3 3 3 := by
  norm_num [pair, ObserverDither.quiet]

theorem amplify (a b u : ℝ) (k : ℕ) (ha : 0 ≤ a)
    (h : a ≤ 25/27*b) :
    (u^2*a)^k ≤ (25/27:ℝ)^k * (u^2*b)^k := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg u)]

-- One cycle writes each candidate on success, in either order.
-- 'bad' and 'good' are the probabilities of successful writes.
def nextError (bad good e : ℝ) := bad + (1-bad)*(1-good)*e

theorem envelope (bad good e r : ℝ) (he : 0 ≤ e) (hg : good ∈ Set.Icc (0:ℝ) 1)
    (hb : 0 ≤ bad) (ratio : bad ≤ r*good) :
    nextError bad good e ≤ r + (1-good)*(e-r) := by
  unfold nextError
  have t := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hg.2)) he
  linarith

theorem cycles (bad good r : ℝ) (hg : good ∈ Set.Icc (0:ℝ) 1)
    (hb : 0 ≤ bad) (ratio : bad ≤ r*good)
    (e : ℕ → ℝ) (he : ∀ n, e n ∈ Set.Icc (0:ℝ) 1)
    (step : ∀ n, e (n+1) ≤ nextError bad good (e n)) (n : ℕ) :
    e n ≤ r + (1-good)^n * (e 0-r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (step n).trans
    apply (envelope bad good (e n) r (he n).1 hg hb ratio).trans
    rw [pow_succ', mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hg.2))

end DeepThought.ObserverSchedule
