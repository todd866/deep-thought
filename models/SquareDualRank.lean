import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Scalar parts of the cheap-column and entrywise-power obstructions. -/
namespace DeepThought.SquareDualRank

theorem incompatible {B t A mass hit rest : ℝ} (large : 4 ≤ B)
    (scale : t * B^2 ≤ 1/10000) (ht : 0 ≤ t) (positive : 0 < A)
    (size : mass ≤ (2+2*B)^2) (signal : hit ≤ -A/2)
    (leak : rest ≤ 216*t*A*mass) (psd : 0 ≤ hit+rest) : False := by
  have sq : mass ≤ 7*B^2 := by nlinarith
  have upper := mul_le_mul_of_nonneg_left sq ht
  have h : t*mass ≤ 7/10000 := by linarith
  have hh := mul_le_mul_of_nonneg_left h positive.le
  linarith

theorem cheap_count {m B : ℝ} (hm : 0 < m)
    (charge : m*(m-1)/2 ≤ m*(2*B)) : m ≤ 4*B+1 := by
  apply le_of_mul_le_mul_left _ hm
  linarith

theorem power_rank {N M r : ℝ} (n : 0 < N)
    (rpos : 0 ≤ r) (small : M ≤ N)
    (trace : N^2*M ≤ r*(N*M+N^2)) : M/2 ≤ r := by
  have upper := mul_le_mul_of_nonneg_left
    (show N*M+N^2 ≤ 2*N^2 by nlinarith) rpos
  apply le_of_mul_le_mul_left _ (show 0 < N^2 by nlinarith)
  linarith

end DeepThought.SquareDualRank
