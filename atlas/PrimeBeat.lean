import PhaseTorus
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace DeepThought.PrimeBeat
open Real Finset
noncomputable section

def gap (n : ℝ) := log ((n+1)/n)

theorem window {n : ℝ} (p : 0 < n) :
    1/(n+1) ≤ gap n ∧ gap n ≤ 1/n := by
  unfold gap
  have u := log_le_sub_one_of_pos (show 0 < (n+1)/n by positivity)
  have l := log_le_sub_one_of_pos (show 0 < ((n+1)/n)⁻¹ by positivity)
  rw [log_inv, inv_div] at l
  constructor
  · linarith [show n/(n+1) + 1/(n+1) = 1 by field_simp]
  · linarith [show (n+1)/n = 1 + 1/n by field_simp]

theorem nonzero {n : ℝ} (p : 0 < n) : 0 < gap n :=
  lt_of_lt_of_le (by positivity) (window p).1

theorem period {n : ℝ} (p : 0 < n) :
    2*π*n ≤ 2*π/gap n ∧ 2*π/gap n ≤ 2*π*(n+1) := by
  obtain ⟨l,u⟩ := window p
  rw [div_le_iff₀ (nonzero p), le_div_iff₀ (nonzero p)]
  rw [le_div_iff₀ p] at u
  rw [div_le_iff₀ (by positivity : 0 < n+1)] at l
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left u (show 0 ≤ 2*π by positivity),
    mul_le_mul_of_nonneg_left l (show 0 ≤ 2*π by positivity)]

theorem drift {n t : ℝ} (p : 0 < n) (pt : 0 ≤ t) (x : ℝ) :
    |cos (x - t*gap n) - cos x| ≤ t/n := by
  have h := abs_cos_sub_cos_le (x-t*gap n) x
  rw [sub_right_comm, sub_self, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg pt (nonzero p).le)] at h
  exact h.trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (window p).2 pt)

theorem reversal {n : ℝ} (p : 0 < n) (x : ℝ) :
    cos (x - π/gap n*gap n) = -cos x := by
  rw [div_mul_cancel₀ _ (nonzero p).ne', cos_sub, cos_pi, sin_pi]
  ring

theorem slowest {a b n : ℝ} (pb : 0 < b) (pn : 0 < n)
    (step : b+1 ≤ a) (budget : a*b ≤ n*(n+1)) :
    (n+1)/n ≤ a/b := by
  have e : b ≤ n := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right step pb.le]
  rw [div_le_div_iff₀ pn pb]
  nlinarith [mul_le_mul_of_nonneg_right step pn.le]

theorem lock {n g : ℝ} (pn : 0 < n) (pg : 0 < g) :
    (∃ x, gap n - g*sin x = 0) ↔ gap n ≤ g := by
  constructor
  · rintro ⟨x,h⟩
    linarith [mul_le_of_le_one_right pg.le (sin_le_one x)]
  · intro h
    have lo : -1 ≤ gap n/g := by
      have := nonzero pn
      linarith [div_pos this pg]
    have hi : gap n/g ≤ 1 := (div_le_one pg).mpr h
    refine ⟨arcsin (gap n/g), ?_⟩
    rw [sin_arcsin lo hi, mul_div_cancel₀ _ pg.ne', sub_self]

theorem witness :
    (19:ℕ)*97*277 = 2*3*5*7*11*13*17 + 1 ∧
    Nat.Prime 19 ∧ Nat.Prime 97 ∧ Nat.Prime 277 ∧ Nat.Prime 2 ∧
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 13 ∧
    Nat.Prime 17 := by norm_num

theorem tenModes :
    log 19 + log 97 + log 277 -
    (log 2 + log 3 + log 5 + log 7 + log 11 + log 13 + log 17) = gap 510510 := by
  unfold gap
  rw [log_div (by norm_num) (by norm_num)]
  repeat rw [← log_mul (by positivity) (by positivity)]
  norm_num

end
end DeepThought.PrimeBeat
