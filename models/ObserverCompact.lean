import ObserverFrame

namespace DeepThought.ObserverCompact
open Finset
variable {n : ℕ}

-- C is a proposed inverse. r contains all measurement and model errors.
-- D is the residual matrix CA-I.
theorem certificate (C D : Fin n → Fin n → ℝ) (r a w : Fin n → ℝ) (R : ℝ)
    (hr : ∀ j, |r j| ≤ R) (ha : ∀ j, |a j| ≤ w j) :
    (∑ i, |∑ j, (C i j * r j + D i j * a j)|) ≤
      (∑ i, ∑ j, |C i j|)*R + ∑ i, ∑ j, |D i j| * w j := by
  rw [sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [sum_mul, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (ha j) (abs_nonneg _))

theorem productError (a b x y u : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hx : |a-x| ≤ u) (hy : |b-y| ≤ u)
    (hu : u ≤ 1) : |a*b-x*y| ≤ 3*u := by
  have tx : |x| ≤ 2 := by
    rw [abs_le] at ha hx ⊢
    constructor <;> linarith
  rw [show a*b-x*y = (a-x)*b+x*(b-y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul hx hb (abs_nonneg _) ((abs_nonneg _).trans hx),
    mul_le_mul tx hy (abs_nonneg _) (by norm_num)]

end DeepThought.ObserverCompact
