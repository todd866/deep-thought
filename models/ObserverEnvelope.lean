import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace DeepThought.ObserverEnvelope

-- Two line segments through (0,0), (s,y), (t,c). Their deviation
-- from v*r is extremal at a vertex. The endpoint errors balance.
theorem witness (s t e A c : ℝ) (hs : 0 ≤ s) (he : 0 < e) (ha : 0 ≤ A)
    (small : e < 1/4) (target : c = 1/2-e) (late : c ≤ t)
    (gap : c-e ≤ t-s) (overlap : (c-A)*s ≤ (e+A)*t) :
    ∃ y v : ℝ, 0 ≤ y ∧ y ≤ e ∧ y ≤ s ∧ c-y ≤ t-s ∧
      0 ≤ v ∧ v ≤ 1 ∧ y ≤ v*s ∧ v*s ≤ y+A ∧ v*t ≤ c ∧ c ≤ v*t+A := by
  have hc : 0 < c := by linarith
  have ht : 0 < t := by linarith
  have hst : 0 < s+t := by linarith
  by_cases h : c*s ≤ e*t
  · have h0 := (div_nonneg hc.le ht.le)
    have h1 := (div_le_one ht).mpr late
    have eq := div_mul_cancel₀ c ht.ne'
    refine ⟨c/t*s,c/t,mul_nonneg h0 hs,?_,mul_le_of_le_one_left hs h1,?_,h0,h1,
      le_rfl,by linarith,eq.le,by linarith⟩
    · rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ ht).mpr h
    · nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ t-s by linarith)]
  · have es : e ≤ s := by nlinarith [mul_le_mul_of_nonneg_right late he.le]
    refine ⟨e,(c+e)/(s+t),he.le,le_rfl,es,gap,div_nonneg (by linarith) hst.le,
      (div_le_one hst).mpr (by linarith),?_,?_,?_,?_⟩ <;>
      field_simp <;> linarith

theorem collapse (s t e A : ℝ) (hs : 0 ≤ s) (order : s ≤ t)
    (wide : 1/4 ≤ e+A) : (1/2-e-A)*s ≤ (e+A)*t := by
  nlinarith [mul_le_mul_of_nonneg_right wide hs,
    mul_le_mul_of_nonneg_left order (show 0 ≤ e+A by linarith)]

end DeepThought.ObserverEnvelope
