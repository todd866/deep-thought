import Mathlib
namespace DeepThought.ArrowResample

-- The disjoint part of the loop mixture has the reference law.
theorem mixtureGap (good ref bad : ℝ) (hg : good ≤ 1)
    (hr : ref ∈ Set.Icc (0:ℝ) 1) (hb : bad ∈ Set.Icc (0:ℝ) 1) :
    |good * ref + (1-good) * bad - ref| ≤ 1-good := by
  rw [show good * ref + (1-good) * bad - ref = (1-good)*(bad-ref) by ring, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hg)]
  have h : |bad-ref| ≤ 1 := by
    rcases hr with ⟨a,b⟩
    rcases hb with ⟨c,d⟩
    rw [abs_le]
    constructor <;> linarith
  exact mul_le_of_le_one_right (by linarith) h

theorem smoothing (x y a b c : ℝ) (ha : 0 ≤ a) :
    a*x*y + b*(x+y) + c ≤ a*((x+y)/2)^2 + b*(x+y) + c := by
  nlinarith [mul_nonneg ha (sq_nonneg (x-y))]

theorem shared (f : ℕ → Bool) (x y k : ℕ) (h : x ≤ y) (d : y - x < k) :
    ∀ i < k, y-x+i < 2*k ∧ f (x+(y-x+i)) = f (y+i) := by
  intro i hi
  constructor
  · omega
  · congr 1
    omega

theorem span (n h : ℕ) (hh : n ≤ 1+11*(h-1)) (hp : 1 ≤ h) :
    n ≤ 11*h-10 := by omega

theorem smallBatch :
    (2^41 : ℕ)*(2^41-1)*561*12*1000 < 15*2*11*(2^100/12) := by decide

theorem bigBatch :
    (2^47 : ℕ)*(2^47-1) > 11*2*((2^100+1535)/1536) ∧
    (2^47 : ℕ)*(2^47-1)*1537*1000000 < 2^127 := by decide
end DeepThought.ArrowResample
