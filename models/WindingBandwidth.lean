import TwistRecord

/-! The probe starts at phase 1, at transverse position 1/q and time 1.
A single reading in turns can resolve a known band of q consecutive windings.
Errors here are deterministic bounds on phase, with exact position and time. -/

namespace DeepThought.WindingBandwidth
open Real TwistRecord
noncomputable section

/-- The reading a is within ε turns of the phase, allowing whole turns. -/
def Read (q n : ℤ) (ε a : ℝ) : Prop :=
  ∃ k : ℤ, |(n : ℝ) / q - (a + k)| ≤ ε

theorem read_iff_flow (q n : ℤ) (ε a : ℝ) :
    Read q n ε a ↔ ∃ e : ℝ, |e| ≤ ε ∧
      flow n (1 / q) 1 1 = Circle.exp (2 * π * (a + e)) := by
  simp only [flow_formula, mul_one, Circle.exp_eq_exp]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨(n : ℝ) / q - (a + k), hk, k, ?_⟩
    ring
  · rintro ⟨e, he, k, hk⟩
    refine ⟨k, ?_⟩
    have eq : (n : ℝ) / q - (a + k) = e := by
      apply mul_left_cancel₀ Real.two_pi_pos.ne'
      simp only [div_eq_mul_inv] at hk ⊢
      linarith
    rwa [eq]

/-- Below half the spacing, even without a prior band the reading
determines the residue of the winding modulo q. -/
theorem congruent {q m n : ℤ} {ε a : ℝ} (hq : 0 < q) (small : 2 * ε * q < 1)
    (hm : Read q m ε a) (hn : Read q n ε a) : q ∣ m - n := by
  obtain ⟨i, hi⟩ := hm
  obtain ⟨j, hj⟩ := hn
  have h : (0 : ℝ) < q := by exact_mod_cast hq
  let gap := (m : ℝ) / q - (a + i) - ((n : ℝ) / q - (a + j))
  have bound : |gap| ≤ 2 * ε := by
    unfold gap
    rw [abs_le] at hi hj ⊢
    constructor <;> linarith
  have eq : ((m - n - q * (i - j) : ℤ) : ℝ) = gap * q := by
    unfold gap
    push_cast
    field_simp
    ring
  have near : |((m - n - q * (i - j) : ℤ) : ℝ)| < 1 := by
    rw [eq, abs_mul, abs_of_pos h]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right bound h.le) small
  have r : |m - n - q * (i - j)| < (1 : ℤ) := by exact_mod_cast near
  rw [abs_lt] at r
  exact ⟨i - j, by omega⟩

theorem unique {q m n : ℤ} {ε a : ℝ} (hq : 0 < q) (band : |m - n| < q)
    (small : 2 * ε * q < 1) (hm : Read q m ε a) (hn : Read q n ε a) : m = n := by
  have d := congruent hq small hm hn
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  have hd : q ∣ |m - n| := by
    rcases le_total 0 (m - n) with h | h
    · rwa [abs_of_nonneg h]
    · rwa [abs_of_nonpos h, dvd_neg]
  exact (not_le.mpr band) (Int.le_of_dvd pos hd)

/-- At half the spacing the midpoint is a possible reading for both
adjacent windings, even in a band as narrow as two candidates. -/
theorem sharp (n q : ℤ) (hq : 1 < q) :
    let ε : ℝ := 1 / (2 * (q : ℝ))
    let a := (n : ℝ) / q + ε
    2 * ε * q = 1 ∧ |n - (n + 1)| < q ∧ Read q n ε a ∧ Read q (n + 1) ε a := by
  have h : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  dsimp only
  refine ⟨by field_simp, by rw [abs_lt]; omega, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · rw [Int.cast_zero, add_zero, sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]
  · push_cast
    rw [add_zero, show ((n : ℝ) + 1) / q - (n / (q : ℝ) + 1 / (2 * q)) =
        1 / (2 * (q : ℝ)) by field_simp; ring, abs_of_pos (by positivity)]

/-- Uniform identifiability over every band of diameter less than q has
an exact tolerance. For q = 1 the band already singles out the winding. -/
theorem threshold_iff {q : ℤ} (hq : 1 < q) (ε : ℝ) :
    (∀ (m n : ℤ) (a : ℝ), |m - n| < q → Read q m ε a → Read q n ε a → m = n) ↔
      2 * ε * q < 1 := by
  have hp : 0 < q := by omega
  constructor
  · intro identify
    by_contra fail
    have h : (0 : ℝ) < q := by exact_mod_cast hp
    have increase : 1 / (2 * (q : ℝ)) ≤ ε := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ))).mpr
      linarith
    obtain ⟨_, band, ⟨i, hi⟩, ⟨j, hj⟩⟩ := sharp 0 q hq
    have eq := identify 0 (0 + 1) _ band ⟨i, hi.trans increase⟩ ⟨j, hj.trans increase⟩
    omega
  · intro small m n a band
    exact unique hp band small

end
end DeepThought.WindingBandwidth
