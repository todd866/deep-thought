import ObserverDitherDesign
import Mathlib.Algebra.BigOperators.Field

noncomputable section
namespace DeepThought.ObserverGrid
open Finset

-- Scaled by n. The one uncertain cell rounds the fractional part f.
theorem rounding (k f : ℝ) :
    (1-f)*k + f*(k+1) = k+f ∧
    (1-f)*(k-(k+f))^2 + f*(k+1-(k+f))^2 = f*(1-f) := by
  constructor <;> ring

theorem worst (f : ℝ) : f*(1-f) ≤ 1/4 := by
  nlinarith [sq_nonneg (f-1/2)]

-- The decoder outputs n times its estimate. At p=1/(2n) the mean
-- is 1/2. Recording any positive bit has probability at most 1/2.
theorem minimax {W : Type} [Fintype W] (mass estimate : W → ℝ)
    (hit : W → Bool) (nonneg : ∀ w, 0 ≤ mass w)
    (total : ∑ w, mass w = 1) (mean : ∑ w, mass w * estimate w = 1/2)
    (rare : (∑ w, if hit w then mass w else 0) ≤ 1/2)
    (blank : ∀ w, hit w = false → estimate w = 0) :
    1/4 ≤ ∑ w, mass w * (estimate w - 1/2)^2 := by
  have point (w : W) :
      mass w * estimate w + mass w / 4 - (if hit w then mass w else 0) ≤
        mass w * (estimate w - 1/2)^2 := by
    cases h : hit w
    · rw [blank w h]
      norm_num
      linarith
    · simp only [ite_true]
      nlinarith [mul_nonneg (nonneg w) (sq_nonneg (estimate w-1))]
  have h := sum_le_sum (s := univ) fun w _ => point w
  rw [sum_sub_distrib, sum_add_distrib, ← sum_div, mean, total] at h
  linarith

-- With one common offset u, revealing it allows a centered residual.
theorem offset (u f : ℝ) (hu : 0 ≤ u) (top : u < 1)
    (lo : 0 ≤ f) (hi : f < 1) :
    let err := (if u < f then (1:ℝ) else 0) + u - 1/2 - f
    (-1/2 ≤ err ∧ err < 1/2) := by
  dsimp only
  split <;> constructor <;> linarith

end DeepThought.ObserverGrid
