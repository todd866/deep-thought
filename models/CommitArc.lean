import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Exact diameter and a covering disk for a vertical slice of the
upper semicircle. The diameter endpoints are the extreme abscissae.
This is the geometric part of a one-bit recovery theorem. -/
namespace DeepThought.CommitArc
noncomputable section

def height (r x : ℝ) := √(r^2 - x^2)

theorem on_arc {r x : ℝ} (h : |x| ≤ r) : x^2 + (height r x)^2 = r^2 := by
  have hx := abs_le.mp h
  rw [height, Real.sq_sqrt (by nlinarith)]
  ring

theorem chord {r a u b v : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : a^2 + u^2 = r^2) (hb : b^2 + v^2 = r^2) (h : a ≤ b) :
    (b-a)^2 + (v-u)^2 ≤ 2*r*(b-a) := by
  have l : 0 ≤ r+a := by nlinarith [sq_nonneg u]
  have t : 0 ≤ r-b := by nlinarith [sq_nonneg v]
  have step : (r-b)*(r+a) ≤ (r+b)*(r-a) := by
    nlinarith [mul_nonneg hr (sub_nonneg.mpr h)]
  have sq : ((r-b)*(r+a))^2 ≤ (u*v)^2 := by
    calc
      _ ≤ (r-b)*(r+a)*((r+b)*(r-a)) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left step (mul_nonneg t l)
      _ = (u*v)^2 := by
        rw [mul_pow, show u^2 = r^2-a^2 by linarith, show v^2 = r^2-b^2 by linarith]
        ring
  have cut : (r-b)*(r+a) ≤ u*v := by nlinarith [mul_nonneg hu hv]
  nlinarith

theorem above {r a u b v x y : ℝ} (hy : 0 ≤ y)
    (ha : a^2 + u^2 = r^2) (hb : b^2 + v^2 = r^2) (hx : x^2 + y^2 = r^2)
    (l : a ≤ x) (t : x ≤ b) :
    (b-x)*u + (x-a)*v ≤ (b-a)*y := by
  have e : ((b-a)*y)^2 - ((b-x)*u+(x-a)*v)^2 =
      (x-a)*(b-x)*((b-a)^2+(u-v)^2) := by
    linear_combination (b-a)^2 * hx - (b-a)*(b-x) * ha - (b-a)*(x-a) * hb
  have pos := mul_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr t))
    (add_nonneg (sq_nonneg (b-a)) (sq_nonneg (u-v)))
  nlinarith only [e, pos, mul_nonneg (sub_nonneg.mpr (l.trans t)) hy]

theorem enclosed {r a u b v x y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ y)
    (ha : a^2 + u^2 = r^2) (hb : b^2 + v^2 = r^2) (hx : x^2 + y^2 = r^2)
    (l : a ≤ x) (t : x ≤ b) :
    4 * ((x-(a+b)/2)^2 + (y-(u+v)/2)^2) ≤ (b-a)^2 + (v-u)^2 := by
  rcases (l.trans t).eq_or_lt with e | e
  · have q := le_antisymm l (t.trans e.ge)
    rw [← q] at hx
    rw [← e] at hb
    have z : y = u := by nlinarith
    have w : v = u := by nlinarith
    rw [← e, ← q, z, w]
    exact le_of_eq (by ring)
  have H := mul_le_mul_of_nonneg_left (above hy ha hb hx l t) (add_nonneg hu hv)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr e)
  linear_combination 4 * (b-a) * hx - 4 * (b-x) * ha - 4 * (x-a) * hb + 4 * H

end
end DeepThought.CommitArc
