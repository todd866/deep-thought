import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepThought.PairDepletion

/-! ### Signed common factor: forward and reverse contributions combine into one directed term -/

theorem forward_add_reverse (a b c : ℝ) : a * c + (-b) * c = (a - b) * c := by
  ring

/-! ### Pair depletion factor -/

noncomputable def theta (a b : ℝ) : ℝ :=
  if |a| + |b| = 0 then 0 else |a - b| / (|a| + |b|)

theorem theta_nonneg (a b : ℝ) : 0 ≤ theta a b := by
  unfold theta
  split
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem theta_le_one (a b : ℝ) : theta a b ≤ 1 := by
  unfold theta
  split
  · exact zero_le_one
  · rename_i h
    have hpos : 0 < |a| + |b| :=
      lt_of_le_of_ne (add_nonneg (abs_nonneg a) (abs_nonneg b)) (Ne.symm h)
    rw [div_le_one hpos]
    calc |a - b| = |a + -b| := by rw [sub_eq_add_neg]
      _ ≤ |a| + |-b| := abs_add_le a (-b)
      _ = |a| + |b| := by rw [abs_neg]

theorem abs_mul_theta (a b c : ℝ) :
    |(a - b) * c| = theta a b * (|a * c| + |b * c|) := by
  unfold theta
  split
  · rename_i h
    have ha : a = 0 := by
      have h1 : |a| ≤ 0 := by linarith [abs_nonneg b]
      exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg a))
    have hb : b = 0 := by
      have h1 : |b| ≤ 0 := by linarith [abs_nonneg a]
      exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg b))
    subst ha
    subst hb
    simp
  · rename_i h
    have hne : |a| + |b| ≠ 0 := h
    simp only [abs_mul]
    rw [← add_mul, ← mul_assoc, div_mul_cancel₀ _ hne]

/-! ### Exact cancellation when the pair is equal -/

theorem theta_self (a : ℝ) : theta a a = 0 := by
  unfold theta
  split
  · rfl
  · rw [sub_self, abs_zero, zero_div]

theorem directed_cancellation (a c : ℝ) : |(a - a) * c| = 0 := by
  rw [abs_mul_theta, theta_self, zero_mul]

/-! ### No gain when the components have opposite signs (no attenuation) -/

theorem theta_eq_one_of_signs (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 0) (h : 0 < |a| + |b|) :
    theta a b = 1 := by
  unfold theta
  rw [ite_eq_right (ne_of_gt h)]
  have hab : 0 ≤ a + -b := by linarith
  rw [sub_eq_add_neg, abs_of_nonneg hab, abs_of_nonneg ha, abs_of_nonpos hb]
  exact div_self (by linarith [abs_of_nonneg ha, abs_of_nonpos hb])

/-! ### Finite sums: paired directed contribution is bounded by attenuated absolute terms -/

theorem abs_sum_le_theta (ι : Type*) (s : Finset ι) (a b c : ι → ℝ) :
    |∑ i ∈ s, (a i - b i) * c i| ≤ ∑ i ∈ s, theta (a i) (b i) * (|a i * c i| + |b i * c i|) := by
  calc
    |∑ i ∈ s, (a i - b i) * c i| ≤ ∑ i ∈ s, |(a i - b i) * c i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, theta (a i) (b i) * (|a i * c i| + |b i * c i|) :=
      Finset.sum_congr rfl fun i _ => abs_mul_theta (a i) (b i) (c i)

theorem abs_sum_le_sum_abs (ι : Type*) (s : Finset ι) (a b c : ι → ℝ) :
    |∑ i ∈ s, (a i - b i) * c i| ≤ ∑ i ∈ s, (|a i * c i| + |b i * c i|) := by
  refine le_trans (abs_sum_le_theta ι s a b c) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  calc theta (a i) (b i) * (|a i * c i| + |b i * c i|)
      ≤ 1 * (|a i * c i| + |b i * c i|) :=
        mul_le_mul_of_nonneg_right (theta_le_one _ _)
          (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = |a i * c i| + |b i * c i| := one_mul _

/-- Each longitudinal factor is reduced to the longitudinal increment. -/
theorem gain (a b : ℝ) : theta a b * |a| ≤ |a-b| := by
  have h := abs_mul_theta a b 1
  simp only [mul_one, mul_add] at h
  linarith [mul_nonneg (theta_nonneg a b) (abs_nonneg b)]

/-- d bounds the longitudinal increment and m times the angular sine. -/
theorem quadratic (a b m s d : ℝ) (hd : |a-b| ≤ d) (hm : m*s ≤ d) :
    theta a b * |a| * (m*s) ≤ d^2 := by
  have h := (gain a b).trans hd
  have hp := mul_nonneg (theta_nonneg a b) (abs_nonneg a)
  rw [sq]
  exact (mul_le_mul_of_nonneg_left hm hp).trans
    (mul_le_mul_of_nonneg_right h (hp.trans h))

end DeepThought.PairDepletion
