import Mathlib
namespace DeepThought.BiasPower

def z (q j : ℕ) : ℚ :=
  (((q:ℚ)+2)^j - (q:ℚ)^j) / (((q:ℚ)+2)^j + (q:ℚ)^j)

theorem positive (q j : ℕ) : 0 ≤ z q j := by
  apply div_nonneg _ (by positivity)
  exact sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) (by linarith) _)

theorem recurrence (q j : ℕ) :
    ((q:ℚ)+1)*z q (j+1) + z q j*z q (j+1) = 1 + ((q:ℚ)+1)*z q j := by
  unfold z
  have a : 0 < ((q:ℚ)+2)^j + (q:ℚ)^j := by positivity
  have b : 0 < ((q:ℚ)+2)^(j+1) + (q:ℚ)^(j+1) := by positivity
  field_simp
  rw [pow_succ,pow_succ]
  ring

theorem upper (q j : ℕ) : ((q:ℚ)+1)*z q j ≤ j := by
  induction j with
  | zero => norm_num [z]
  | succ j ih =>
    push_cast
    linarith [recurrence q j,mul_nonneg (positive q j) (positive q (j+1))]

theorem lower (q j : ℕ) :
    3*((q:ℚ)+1)^2 * (j - ((q:ℚ)+1)*z q j) ≤ (j:ℚ)*((j:ℚ)^2-1) := by
  induction j with
  | zero => norm_num [z]
  | succ j ih =>
    have b := mul_le_mul (upper q j) (upper q (j+1))
      (mul_nonneg (by positivity) (positive q (j+1))) (by positivity)
    have c := congrArg (fun t : ℚ => ((q:ℚ)+1)^2*t) (recurrence q j)
    push_cast at b ⊢
    linarith

theorem criterion (q k : ℕ) :
    ((k:ℚ)-3)*((q:ℚ)+2)^k ≤ ((k:ℚ)+1)*(q:ℚ)^k ↔
    ((k:ℚ)-1)*z q k ≤ 2 := by
  unfold z
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem anti (q p k : ℕ) (h : q ≤ p) : z p k ≤ z q k := by
  have a : (q:ℚ) ≤ p := by exact_mod_cast h
  have b := pow_le_pow_left₀ (show 0 ≤ (q:ℚ)*(p+2) by positivity)
    (show (q:ℚ)*(p+2) ≤ (p:ℚ)*(q+2) by linarith) k
  rw [mul_pow,mul_pow] at b
  unfold z
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem boundary (q k : ℕ) (hk : 6 ≤ k) (eq : 2*(q+2) = k*(k-1)) :
    2 < ((k:ℚ)-1)*z q k := by
  have h : (6:ℚ) ≤ k := by exact_mod_cast hk
  have e : 2*((q:ℚ)+2) = (k:ℚ)*(k-1) := by
    rw [← Nat.cast_one (R := ℚ),← Nat.cast_sub (by omega : 1 ≤ k)]
    exact_mod_cast eq
  have a : 0 ≤ (k:ℚ)-6 := by linarith
  have gap : ((q:ℚ)+2)*((k:ℚ)^2-1) < 3*((q:ℚ)+1)^2 := by
    rw [show (q:ℚ) = (k:ℚ)*(k-1)/2-2 by linarith]
    linarith [pow_nonneg a 4,pow_nonneg a 3,pow_nonneg a 2]
  by_contra! bad
  have l := mul_le_mul_of_nonneg_left (lower q k) (show 0 ≤ (k:ℚ)-1 by linarith)
  have b := mul_le_mul_of_nonneg_left bad (show 0 ≤ 3*((q:ℚ)+1)^3 by positivity)
  have c := congrArg (fun t : ℚ => (3*((q:ℚ)+1)^2 - ((k:ℚ)^2-1))*t) e
  linarith

theorem sharp (q k : ℕ) (hk : k%2 = 0) (pos : 0 < k) :
    ((k:ℚ)-1)*z q k ≤ 2 ↔ k*(k-1) ≤ 2*(q+1) := by
  have h : 1 ≤ (k:ℚ) := by exact_mod_cast pos
  constructor
  · intro win
    by_contra! low
    have ev : 2 ∣ k*(k-1) := dvd_mul_of_dvd_left (by omega) _
    obtain ⟨r,hr⟩ := ev
    let p := r-2
    have eq : 2*(p+2) = k*(k-1) := by unfold p; omega
    have bad : 2 < ((k:ℚ)-1)*z p k := by
      by_cases big : 6 ≤ k
      · exact boundary p k big eq
      have four : k = 4 := by
        have : k = 2 ∨ k = 4 := by omega
        rcases this with e|e
        · subst k; norm_num at low; omega
        · exact e
      subst k
      have pp : p = 4 := by norm_num at eq; omega
      rw [pp]; norm_num [z]
    exact (not_lt_of_ge win) (bad.trans_le
      (mul_le_mul_of_nonneg_left (anti q p k (by unfold p; omega)) (by linarith)))
  · intro win
    have e : (k:ℚ)*(k-1) ≤ 2*((q:ℚ)+1) := by
      rw [← Nat.cast_one (R := ℚ),← Nat.cast_sub (by omega : 1 ≤ k)]
      exact_mod_cast win
    apply le_of_mul_le_mul_left _ (show 0 < (q:ℚ)+1 by positivity)
    linarith [mul_le_mul_of_nonneg_left (upper q k) (show 0 ≤ (k:ℚ)-1 by linarith)]

end DeepThought.BiasPower
