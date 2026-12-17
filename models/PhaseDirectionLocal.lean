import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepThought.PhaseDirectionLocal
open Finset

/-- Each local clean sign is fair. Flips on positive and negative inputs
have respective unconditional masses a and b within a fixed seed. -/
theorem bias (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(1/2-a+b) - (1/2-b+a)| ≤ 2*(a+b) := by
  rw [abs_le]
  constructor <;> linarith

theorem triple {x y z a b c : ℝ}
    (hx : |x| ≤ 2*a) (hy : |y| ≤ 2*b) (hz : |z| ≤ 2*c) :
    x*y*z ≤ 8*(a*b*c) := by
  have h := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  calc
    _ ≤ |x*y*z| := le_abs_self _
    _ = |x| * |y| * |z| := by rw [abs_mul, abs_mul]
    _ ≤ 2*a*(2*b)*(2*c) := mul_le_mul h hz (abs_nonneg _)
      ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans h)
    _ = _ := by ring

theorem local_floor {I : Type} (s : Finset I) (w x y z a b c : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∀ i ∈ s, |x i| ≤ 2*a i)
    (hy : ∀ i ∈ s, |y i| ≤ 2*b i)
    (hz : ∀ i ∈ s, |z i| ≤ 2*c i)
    (allFlip : ∑ i ∈ s, w i * (a i*b i*c i) = 1/1000)
    (bad : ℝ) (hbad : 0 ≤ bad) :
    501/1000 ≤ 1/2 + ((1/2 - 2*(244/1000) + 4*bad) -
      ∑ i ∈ s, w i * (x i*y i*z i))/4 := by
  have h := sum_le_sum (s := s) fun i hi => mul_le_mul_of_nonneg_left
    (triple (hx i hi) (hy i hi) (hz i hi)) (hw i hi)
  simp_rw [mul_left_comm (w _) (8:ℝ), ← mul_sum, allFlip] at h
  linarith

theorem peak_pair {x y : ℝ} (h : 1/4 ≤ x+y) :
    1/5 ≤ max (x-1/40) 0 + max (y-1/40) 0 := by
  linarith [le_max_left (x-1/40) 0, le_max_left (y-1/40) 0]

/-- D is the sum of flip-weighted distances, T the sum of excesses.
S counts negative-product pair flips with multiplicity and H triple flips. -/
theorem private_floor {D T S H R : ℝ}
    (peak : 3/800 ≤ D-T) (pair : S ≤ T) (tripleBad : 0 ≤ H)
    (reverse : R ≤ 8/1000) :
    1017/2000 ≤ 1/2 + ((1/2 - 2*(244/1000) + 4*(2*D-2*S+4*H)) - R)/4 := by
  linarith

/-- Only two event probabilities need upper bounds, even when the
three flips are correlated and the directions have different error laws. -/
theorem calibrated {F R q t dq dt : ℝ}
    (forward : 1/2 - 2*q ≤ F) (reverse : R ≤ 8*t)
    (odd : q ≤ 244/1000 + dq) (all : t ≤ 1/1000 + dt) :
    501/1000 - dq/2 - 2*dt ≤ 1/2 + (F-R)/4 := by
  linarith

theorem separates {F R q t dq dt : ℝ}
    (forward : 1/2 - 2*q ≤ F) (reverse : R ≤ 8*t)
    (odd : q ≤ 244/1000 + dq) (all : t ≤ 1/1000 + dt)
    (margin : dq + 4*dt < 1/500) : R < F := by
  linarith

end DeepThought.PhaseDirectionLocal
