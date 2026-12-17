import ObserverGrid
import Mathlib.Tactic.LinearCombination

namespace DeepThought.ObserverMemory
open Finset

-- Average of a quadratic over a bin of width w centred at t.
theorem midpoint (a b t w : ℝ) :
    let R := fun x : ℝ => a+b*x-x^2
    let P := fun x : ℝ => a*x+b*x^2/2-x^3/3
    P (t+w/2) - P (t-w/2) = w*R t - w^3/12 := by
  dsimp
  ring

theorem quantization (a t w : ℝ) :
    let P := fun x : ℝ => (x-a)^3/3
    P (t+w/2) - P (t-w/2) = w*(t-a)^2 + w^3/12 := by
  dsimp
  ring

theorem cubes {M : ℕ} (w : Fin M → ℝ) (pos : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (d : ℝ) (width : M*d = 1) :
    d^2 ≤ ∑ i, (w i)^3 := by
  have h (i : Fin M) : 3*d^2*w i - 2*d^3 ≤ w i ^ 3 := by
    have hd : 0 ≤ d := by
      by_contra! bad
      have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg M : (0:ℝ) ≤ M) bad.le
      linarith
    nlinarith [mul_nonneg (sq_nonneg (w i-d)) (show 0 ≤ w i+2*d by linarith [pos i])]
  have g := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_sub_distrib, ← mul_sum, total, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at g
  nlinarith [congrArg (fun z : ℝ => z*d^2) width]

theorem minimax {M : ℕ} (w R : Fin M → ℝ) (pos : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) (d : ℝ) (width : M*d = 1)
    (risk : ℝ) (upper : ∀ i, R i ≤ risk)
    (avg : 1/12 + (∑ i, w i ^ 3)/12 ≤ ∑ i, (w i * R i - w i ^ 3/12)) :
    1/12 + d^2/6 ≤ risk := by
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (upper i) (pos i)
  rw [← sum_mul, total] at h
  rw [sum_sub_distrib, ← sum_div] at avg
  linarith [cubes w pos total d width]

theorem sharp (d s : ℝ) :
    (1-d^2)/12 + d^2*s*(1-s) = 1/12 + d^2/6 - (d*(s-1/2))^2 := by ring

-- Integral of f(1-f) from zero to one and completion of the square.
theorem baseline : (1:ℝ)^2/2-1^3/3 = 1/6 := by norm_num

theorem integrated (a u : ℝ) :
    1/6+a^2+2*(1-u)*a =
    1/12+(a-u+1/2)^2+a+(1/12-(u-1/2)^2) := by ring

end DeepThought.ObserverMemory
