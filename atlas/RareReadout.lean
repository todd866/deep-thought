import Mathlib

namespace DeepThought.RareReadout

/-- Near alignment forces both radii when the score exceeds the first weight. -/
theorem radii (L h t x y : ℝ) (large : 2 ≤ L) (pos : 0 < h)
    (first : x ≤ L) (second : y ≤ 1) (score : L + h - t ≤ x + y)
    (close : t < h/2) : L/2 ≤ x ∧ h/2 ≤ y := by
  constructor <;> linarith

/-- In the wide tolerance regime use just the first radius. -/
theorem oneRadius (L h t x y : ℝ) (large : 2 ≤ L) (small : t ≤ L/4)
    (pos : 0 ≤ h) (second : y ≤ 1) (score : L + h - t ≤ x + y) :
    L/4 ≤ x := by linarith

theorem jointBudget (b δ u v : ℝ) (hb : 0 < b) (hb' : b ≤ 1/4)
    (hd : 0 ≤ δ) (hu : u ≤ δ/2) (hv : v ≤ δ/(4*b)) :
    (1-2*b)*u + 2*b*v ≤ δ := by
  have h := (le_div_iff₀ (by positivity : 0 < 4*b)).mp hv
  have p := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-2*b by linarith)
  nlinarith [mul_nonneg hb.le hd]

theorem disjointBudget (δ b : ℝ) (hb : 0 < b) (hd : δ ≤ 1/4)
    (gap : b < δ) :
    1-δ ≤ (1-(δ+b)/2)*(1-(δ-b)/2) ∧
    b ≤ ((δ+b)/2)*(1-(δ-b)/2) := by
  have pos : 0 ≤ δ-b := by linarith
  constructor
  · nlinarith [mul_nonneg pos (show 0 ≤ δ+b by linarith)]
  · nlinarith [mul_nonneg pos (show 0 ≤ 2-δ-b by linarith)]

end DeepThought.RareReadout
