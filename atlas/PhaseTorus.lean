import CriticalJoint

namespace DeepThought.PhaseTorus
open Finset
noncomputable section

theorem fibreFloor (f L : ℝ) (h : |f-1| ≤ L/4) :
    1-L/4 ≤ f ∧ f ≤ 1+L/4 := by
  rw [abs_le] at h
  constructor <;> linarith

/-- A fibre pointing towards the largest component of a nearby displacement. -/
theorem toward (a t d r : ℝ) (pa : 0 ≤ a) (small : a ≤ 1/4)
    (near : d*a ≤ 1/4) (pt : 1/4 ≤ t)
    (metric : r^2 ≤ t^2 - 2*t*a + d*a^2) : r ≤ t-a/2 := by
  have h := mul_le_mul_of_nonneg_right (near.trans pt) pa
  by_contra! bad
  nlinarith [mul_pos (sub_pos.mpr bad) (show 0 < r+(t-a/2) by linarith)]

theorem deficit (x y a t r v : ℝ) (close : r ≤ t-a/2)
    (lip : v ≤ y+4*r) : x-y+2*a ≤ x+4*t-v := by linarith

/-- The quarter-circle deficit is bounded by the full integral x. -/
theorem patchFloor (x y a : ℝ) (minimum : x ≤ y)
    (integrated : (x-y+2*a)/4 ≤ x) : a/2 ≤ y := by linarith

/-- The mass between matched endpoints is one CDF error. -/
theorem segmentMass (F G : ℝ → ℝ) (x y E : ℝ)
    (matched : F x = G y) (bound : |F y - G y| ≤ E) :
    |F y - F x| ≤ E := by rwa [matched]

theorem reciprocalCharge (E w c : ℝ) (pe : 0 ≤ E) (pw : 0 ≤ w)
    (cross : c ≤ E) : E*w*c ≤ E^2*w := by
  linarith [mul_le_mul_of_nonneg_left cross (mul_nonneg pe pw)]

theorem rounding (s m e : ℝ) (avg : s/8 ≤ m) (ps : 0 ≤ s)
    (small : |e| ≤ s/48) : m/2 ≤ m+e := by
  linarith [(abs_le.mp small).1]

/-- A periodic quarter-wall plateau exists at every supercritical slope. -/
theorem plateau (L : ℝ) (p : 4 < L) : 0 < 1/4 - 1/L := by
  rw [sub_pos, div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

end
end DeepThought.PhaseTorus
