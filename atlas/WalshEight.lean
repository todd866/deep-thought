import Mathlib

namespace DeepThought.WalshEight
noncomputable section

def bitDot (a b : ℕ) : ℕ :=
  (a % 2) * (b % 2) + ((a / 2) % 2) * ((b / 2) % 2) + ((a / 4) % 2) * ((b / 4) % 2)

def walsh (i : Fin 8) (j : Fin 7) : ℤ :=
  if bitDot i.val (j.val + 1) % 2 = 0 then 1 else -1

private theorem walsh_rows :
    ∀ i j : Fin 8, (∑ k : Fin 7, walsh i k * walsh j k) = if i = j then 7 else -1 := by
  decide

private theorem walsh_cols :
    ∀ i j : Fin 7, (∑ k : Fin 8, walsh k i * walsh k j) = if i = j then 8 else 0 := by
  decide

def q (i : Fin 8) (j : Fin 7) : ℝ :=
  (walsh i j : ℝ) / Real.sqrt 8

theorem rows (i j : Fin 8) :
    (∑ k, q i k * q j k) = if i = j then 7/8 else -(1/8) := by
  have hsq : Real.sqrt 8 * Real.sqrt 8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hsum : (∑ k : Fin 7, q i k * q j k) =
      ((∑ k : Fin 7, walsh i k * walsh j k : ℤ) : ℝ) / 8 := by
    simp only [q, div_mul_div_comm, hsq, ← Finset.sum_div]
    push_cast
    rfl
  rw [hsum]
  have hz : ((∑ k : Fin 7, walsh i k * walsh j k : ℤ) : ℝ) =
      if i = j then (7 : ℝ) else (-1 : ℝ) := by
    split_ifs with h
    · exact_mod_cast (by simpa [h] using walsh_rows i j)
    · exact_mod_cast (by simpa [h] using walsh_rows i j)
  rw [hz]
  split_ifs <;> norm_num

theorem cols (i j : Fin 7) :
    (∑ k, q k i * q k j) = if i = j then 1 else 0 := by
  have hsq : Real.sqrt 8 * Real.sqrt 8 = (8 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hsum : (∑ k : Fin 8, q k i * q k j) =
      ((∑ k : Fin 8, walsh k i * walsh k j : ℤ) : ℝ) / 8 := by
    simp only [q, div_mul_div_comm, hsq, ← Finset.sum_div]
    push_cast
    rfl
  rw [hsum]
  have hz : ((∑ k : Fin 8, walsh k i * walsh k j : ℤ) : ℝ) =
      if i = j then (8 : ℝ) else (0 : ℝ) := by
    split_ifs with h
    · exact_mod_cast (by simpa [h] using walsh_cols i j)
    · exact_mod_cast (by simpa [h] using walsh_cols i j)
  rw [hz]
  split_ifs <;> norm_num

end
end DeepThought.WalshEight
