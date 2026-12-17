import Std

/-! Integer lengths in common units. The crossing width is factored out.
The interval geometry and the general block estimate are written proofs. -/
namespace DeepThought.SquareDirection

def missFactor (scale short : Int) := scale - short

theorem reversal (scale a b c d : Int) (same : a + b = c + d) :
    missFactor scale b - missFactor scale d =
      -(missFactor scale a - missFactor scale c) := by
  unfold missFactor
  omega

theorem signal (scale b d h : Int) (width : 0 < h) (order : b < d) :
    h * missFactor scale d < h * missFactor scale b := by
  apply Int.mul_lt_mul_of_pos_left _ width
  unfold missFactor
  omega

/-- A weighted mixture of opposite drifts cancels a nonzero gap only
when both directions have the same weight. -/
theorem cancellation (forward backward gap : Int) (nz : gap ≠ 0) :
    forward * gap + backward * (-gap) = 0 ↔ forward = backward := by
  rw [Int.mul_neg, ← Int.sub_eq_add_neg, ← Int.sub_mul]
  constructor
  · intro h
    have eq : (forward - backward) * gap = 0 * gap := by
      rw [h, Int.zero_mul]
    have := Int.eq_of_mul_eq_mul_right nz eq
    omega
  · rintro rfl
    rw [Int.sub_self, Int.zero_mul]

end DeepThought.SquareDirection
