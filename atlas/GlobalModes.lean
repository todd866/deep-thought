import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DeepThought.GlobalModes
open Finset

/-- The jth forward difference uses only samples 0 through j. -/
def diff (f : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, k => f k
  | j+1, k => diff f j (k+1) - diff f j k

theorem noise (f : ℕ → ℂ) (n : ℕ) (ε : ℝ) (past : ∀ k ≤ n, ‖f k‖ ≤ ε)
    (j k : ℕ) (h : j+k ≤ n) : ‖diff f j k‖ ≤ 2^j*ε := by
  induction j generalizing k with
  | zero => simpa [diff] using past k (by omega)
  | succ j ih =>
    rw [diff,pow_succ]
    exact (norm_sub_le _ _).trans (by linarith [ih (k+1) (by omega), ih k (by omega)])

theorem geometric (z : ℂ) (j k : ℕ) :
    diff (fun i => z^i) j k = z^k*(z-1)^j := by
  induction j generalizing k with
  | zero => simp [diff]
  | succ j ih => rw [diff,ih,ih]; ring

/-- Extrapolation identity for one frequency. -/
theorem expansion (z : ℂ) (n : ℕ) :
    z^(2*n) = ∑ j ∈ range (2*n+1), ((2*n).choose j : ℂ) * (z-1)^j := by
  have e := add_pow (z-1) 1 (2*n)
  simpa [mul_comm] using e

/-- Apply to the difference table of the measured Fourier coefficient.
High differences are controlled by the frequency cap. -/
theorem budget (n : ℕ) (d : ℕ → ℂ) (ε A r : ℝ)
    (he : 0 ≤ ε) (ha : 0 ≤ A) (hr : 0 ≤ r) (hu : r ≤ 1)
    (lo : ∀ j ≤ n, ‖d j‖ ≤ 2^j*ε)
    (hi : ∀ j > n, ‖d j‖ ≤ A*r^j) :
    ‖∑ j ∈ range (2*n+1), ((2*n).choose j : ℂ)*d j‖ ≤
      2^(2*n)*(2^n*ε + A*r^(n+1)) := by
  let B := (2:ℝ)^n*ε + A*r^(n+1)
  have one (j : ℕ) : ‖d j‖ ≤ B := by
    unfold B
    by_cases h : j ≤ n
    · exact (lo j h).trans ((mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) he).trans
        (le_add_of_nonneg_right (by positivity)))
    · exact (hi j (by omega)).trans ((mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr hu (show n+1 ≤ j by omega)) ha).trans
        (le_add_of_nonneg_left (by positivity)))
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ range (2*n+1), ((2*n).choose j : ℝ)*B := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (one j) (by positivity)
    _ = _ := by rw [← sum_mul,← Nat.cast_sum,Nat.sum_range_choose]; simp [B]

end DeepThought.GlobalModes
