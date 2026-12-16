import ScatterLoads

/-! Sparse readings from a second paired scan can be inconsistent
only when all are combined. Every single deletion has a witness in
the original infinite, reversible system. -/
namespace DeepThought.ScatterObstruction
open ScatterLine ScatterCube ScatterTorus ScatterRepeat
noncomputable section

def amount (k : ℕ) : ℝ := (1/2 : ℝ) * (1/4 : ℝ)^(2*k)

/-- Reading zero tests the junction. The remaining readings test the
odd pairs, which compare successive outgoing loads at even indices. -/
def reading (p : Cube) (k : ℕ) (s : State Bool) : ℕ → Prop
  | 0 => delta p s 0 = 0
  | i+1 => delta p s (2*i+1) = if i = k then amount k else 0

theorem impossible (p : Cube) (k : ℕ) :
    ¬ ∃ s ∈ paired p, ∀ i ≤ k+1, reading p k s i := by
  rintro ⟨s, h, readings⟩
  have vanish (i : ℕ) (hi : i ≤ k) : outgoing s (2*i) = 0 := by
    induction i with
    | zero =>
      have a := readings 0 (by omega)
      rw [reading, junction h] at a
      rw [Nat.mul_zero]
      linarith [nonneg s 0, nonneg s 1]
    | succ i ih =>
      have a := readings (i+1) (by omega)
      rw [reading, remote h, ite_eq_right (by omega), ih (by omega)] at a
      rw [Nat.mul_succ]
      linarith
  have a := readings (k+1) le_rfl
  rw [reading, remote h, vanish k le_rfl, ite_eq_left rfl] at a
  have ha : 0 < amount k := by unfold amount; positivity
  linarith [nonneg s (2*k+2)]

/-- Removing observation j allows a positive block starting just after
the missing link. Removing the final observation leaves the zero block. -/
def block (k j n : ℕ) : ℝ :=
  if 2*j ≤ n ∧ n ≤ 2*k then amount k else 0

theorem fits (p : Cube) (k j : ℕ) : ∃ s ∈ paired p, outgoing s = block k j := by
  apply (ScatterLoads.possible p _).mpr
  intro n
  refine ⟨by unfold block amount; split <;> positivity, ?_⟩
  apply le_trans _ (ScatterTolerance.floor p n)
  unfold block amount
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) h.2) (by norm_num)
  · positivity

theorem deletion (p : Cube) (k j : ℕ) (hj : j ≤ k+1) :
    ∃ s ∈ paired p, ∀ i ≤ k+1, i ≠ j → reading p k s i := by
  obtain ⟨s, h, b⟩ := fits p k j
  refine ⟨s, h, ?_⟩
  intro i hi ne
  cases i with
  | zero =>
    rw [reading, junction h, b, block, block, ite_eq_right (by omega),
      ite_eq_right (by omega), add_zero, neg_zero]
  | succ i =>
    rw [reading, remote h, b, block, block]
    split_ifs <;> first | exact sub_self _ | exact sub_zero _ | omega

end
end DeepThought.ScatterObstruction
