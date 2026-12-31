import Mathlib

namespace DeepThought.ViscousForecast

-- Scalar identities from the shear. Analytic estimates are in the note.
theorem norm_bound (s c j : ℝ) (circle : s^2 + c^2 = 1) (hj : 1 ≤ j) :
    (c^2)^2 + (s / j)^2 ≤ 1 := by
  have h : 0 < j^2 := by positivity
  have h' : s^2 / j^2 ≤ s^2 := by
    rw [div_le_iff₀ h]
    nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ j^2-1 by nlinarith)]
  rw [div_pow]
  nlinarith [sq_nonneg c, sq_nonneg s, mul_nonneg (sq_nonneg c) (sq_nonneg s)]

theorem initial_primitive (j s c sn cs : ℝ) (hj : j ≠ 0) :
    (-s * sn + c * (j*c*cs))/j = c^2*cs - s/j*sn ∧
    -(-s * cs - c * (j*c*sn))/j = c^2*sn + s/j*cs := by
  constructor <;> field_simp <;> ring

theorem integrated_residual (j : ℝ) (hj : 1 ≤ j) :
    (3 + 5*j/2 + j^2/3) + j^2 + j/2 ≤ (22/3)*j^2 := by
  nlinarith

theorem retained (ν j response : ℝ) (hj : 1 ≤ j) (hn : 0 ≤ ν)
    (band : ν*j^2 ≤ 1/32)
    (error : |response - 1/2| ≤ ν*((3 + 5*j/2 + j^2/3) + j^2 + j/2)) :
    1/4 < response := by
  have h := mul_le_mul_of_nonneg_left (integrated_residual j hj) hn
  linarith [abs_le.mp error |>.1]

theorem memory_sign (a b : ℝ) (ha : 1/4 ≤ a)
    (bad : b ≤ 0) : 1/16 ≤ (a-b)^2 := by nlinarith

theorem error_count (m mistakes : ℕ) (errorSq : ℝ)
    (lower : (mistakes : ℝ) / 16 ≤ m * errorSq) (upper : errorSq ≤ 1/256) :
    16 * mistakes ≤ m := by
  have h : 16 * (mistakes : ℝ) ≤ m := by
    linarith [mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  exact_mod_cast h

open Finset

def volume (m r : ℕ) := ∑ i ∈ range (r+1), m.choose i

theorem binomial_budget (m r : ℕ) (hr : r ≤ m) :
    volume m r * 16^(m-r) ≤ 17^m := by
  unfold volume
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ range (r+1), 1^i * 16^(m-i) * m.choose i := by
      apply sum_le_sum
      intro i hi
      have h : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [one_pow, one_mul, mul_comm (m.choose i)]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ ∑ i ∈ range (m+1), 1^i * 16^(m-i) * m.choose i := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intros; exact Nat.zero_le _
    _ = _ := by simpa using (add_pow (1:ℕ) 16 m).symm

theorem small_ball (m r : ℕ) (hr : 16*r ≤ m) :
    (volume m r)^8 ≤ 2^(3*m) := by
  have h := Nat.pow_le_pow_left (binomial_budget m r (by omega)) 8
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  have q : 2^(30*m) ≤ 16^((m-r)*8) := by
    change 2^(30*m) ≤ ((2:ℕ)^4)^((m-r)*8)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2:ℕ)^(30*m) by positivity)
  calc
    _ ≤ (volume m r)^8 * 16^((m-r)*8) := Nat.mul_le_mul_left _ q
    _ ≤ 17^(m*8) := h
    _ ≤ 2^(3*m)*2^(30*m) := by
      rw [mul_comm m 8, pow_mul, ← pow_add, show 3*m+30*m=33*m by omega, pow_mul]
      exact Nat.pow_le_pow_left (by decide) m

theorem forecast_bits (m b r : ℕ) (hr : 16*r ≤ m)
    (cover : 2^m ≤ 2^b * volume m r) : 5*m ≤ 8*b := by
  have h := Nat.pow_le_pow_left cover 8
  rw [mul_pow, ← pow_mul, ← pow_mul] at h
  have u := h.trans (Nat.mul_le_mul_left _ (small_ball m r hr))
  rw [← pow_add] at u
  have v : m*8 ≤ b*8+3*m := by
    by_contra! hh
    exact (not_lt_of_ge u) (Nat.pow_lt_pow_right (by decide) hh)
  omega

theorem sufficient_bits (K : ℕ) : (65:ℕ)^(2*K) ≤ 2^(14*K) := by
  rw [pow_mul, pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

end DeepThought.ViscousForecast
