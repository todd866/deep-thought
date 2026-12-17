import Init

namespace DeepThought.PhaseCalibrationBoundary

-- The first two endpoints suffice for all four lanes in the marginal null.
set_option exponentiation.threshold 7000 in
theorem nullEndpoints :
    401^1200 ≥ 20*400^1200 ∧ 397^1200*401^5000 ≥ 20*400^6200 := by
  decide +kernel

-- A prefix consists of k full periods and r residual ticks. Replacing
-- the residual factors by 401/400 only increases wealth.
theorem periodicBound (a d k r : Nat) (block : a ≤ 400^d)
    (short : r < 16) : a^k * 401^r < 20 * 400^(d*k+r) := by
  have small : 401^r < 20 * 400^r := by
    exact (show ∀ i : Fin 16, 401^i.val < 20 * 400^i.val by decide) ⟨r,short⟩
  rw [Nat.pow_add, Nat.pow_mul, ← Nat.mul_assoc, Nat.mul_comm 20, Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left block k))
    (Nat.mul_lt_mul_of_pos_left small (by exact Nat.pow_pos (Nat.pow_pos (by decide))))

theorem noCross (k r : Nat) (short : r < 16) :
    (397*401^3)^k * 401^r < 20 * 400^(4*k+r) ∧
    (385*401^15)^k * 401^r < 20 * 400^(16*k+r) :=
  ⟨periodicBound _ 4 k r (by decide) short, periodicBound _ 16 k r (by decide) short⟩

theorem laneCounts : 244*4 + 1*16 + 8 = 1000 ∧ 8*100 < 95*1000 := by decide

end DeepThought.PhaseCalibrationBoundary
