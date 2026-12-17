import PhaseCycleGame
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace DeepThought.PhaseCycleCount
open DeepThought.PhaseCycleGame Finset

-- Internal random coins are integrated out. Inputs contain exactly h ticks.
abbrev Rule := (h : ℕ) → (Fin h → ℕ) → ℝ

def blockMean (f : Rule) (h : ℕ) (word : ℕ → ℕ) (j : ℕ) : ℝ :=
  (∑ i ∈ range 1000, f h (fun s => word (1000*j+i+s.val))) / 1000

theorem matchBlock (f : Rule) (h k j : ℕ) (safe : j+h < 2375*k) :
    blockMean f h (padded k) j = blockMean f h base 0 := by
  unfold blockMean
  apply congrArg (fun a : ℝ => a / 1000)
  apply sum_congr rfl
  intro i hi
  apply congrArg (f h)
  funext s
  simpa only [Nat.mul_zero, Nat.zero_add] using
    sameWindow k h j i s.val safe (mem_range.mp hi) s.isLt

theorem count (f : Rule) (nn : ∀ h x, 0 ≤ f h x) (h k : ℕ) (large : h < k)
    (level : (∑ j ∈ range (2376*k), blockMean f h (padded k) j) ≤ 2376*(k:ℝ)/20) :
    (2375*(k:ℝ)-h)*blockMean f h base 0 ≤ 2376*(k:ℝ)/20 := by
  have trunc :  h ≤ 2375*k := by omega
  calc
    _ = ∑ _j ∈ range (2375*k-h), blockMean f h base 0 := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub trunc, Nat.cast_mul, Nat.cast_ofNat]
    _ = ∑ j ∈ range (2375*k-h), blockMean f h (padded k) j := by
      apply sum_congr rfl
      intro j hj
      have := mem_range.mp hj
      exact (matchBlock f h k j (by omega)).symm
    _ ≤ ∑ j ∈ range (2376*k), blockMean f h (padded k) j := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro j _ _
      exact div_nonneg (sum_nonneg fun _ _ => nn _ _) (by norm_num)
    _ ≤ _ := level

theorem sequential (f : Rule) (nn : ∀ h x, 0 ≤ f h x)
    (level : ∀ h k : ℕ, 0 < k →
      (∑ j ∈ range (2376*k), blockMean f h (padded k) j) ≤ 2376*(k:ℝ)/20) :
    (⨆ h, blockMean f h base 0) ≤ 594/11875 := by
  apply anytime
  intro h k hk
  exact count f nn h k hk (level h k (by omega))

end DeepThought.PhaseCycleCount
