import Mathlib

namespace DeepThought.ParityArrow
open Finset
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

-- Independent of the exact distribution inside each decoded fibre.
theorem fibreTV (P Q : X → ℝ) (D : Y → X) [DecidableEq X]
    (w R : Y → ℝ) (hw : ∀ y, 0 ≤ w y)
    (norm : ∀ x, ∑ y ∈ univ.filter (fun y => D y = x), w y = 1)
    (a : ℝ) (ha : 0 ≤ a) :
    (∑ y, |(R y + a * w y * P (D y)) - (R y + a * w y * Q (D y))|) =
      a * ∑ x, |P x - Q x| := by
  rw [← sum_fiberwise univ D (fun y =>
    |(R y + a * w y * P (D y)) - (R y + a * w y * Q (D y))|), mul_sum]
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ y ∈ univ.filter (fun y => D y = x), w y * (a * |P x - Q x|) := by
      apply sum_congr rfl
      intro y hy
      rw [(mem_filter.mp hy).2, add_sub_add_left_eq_sub, ← mul_sub,
        abs_mul, abs_of_nonneg (mul_nonneg ha (hw y))]
      ring
    _ = _ := by rw [← sum_mul, norm, one_mul]

theorem orderBound (m k q b : ℕ) (hm : 0 < m)
    (budget : m*b ≤ q) (small : q < m*k) : b < k := by
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt budget small) (Nat.zero_le _)

theorem cubicPower (c : ℝ) (m : ℕ) :
    |c^m|^3 = |c|^(3*m) := by rw [abs_pow, ← pow_mul, Nat.mul_comm]

-- Source signs at offsets 0,1,3 for the random rotation of 001011.
def sign (i : ℕ) : ℤ := if i%6 = 2 ∨ i%6 = 4 ∨ i%6 = 5 then -1 else 1

theorem forward :
    (∑ i ∈ range 6, sign i * sign (i+1) * sign (i+3)) = 4 := by decide

theorem backward :
    (∑ i ∈ range 6, sign i * sign (i+2) * sign (i+3)) = -4 := by decide

end
end DeepThought.ParityArrow
