import ScatterGate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The sign of the conserved mean is the strict majority of a binary
input. A zero mean leaves a tie. All error counts refer to changes of
the initial votes, with no stochastic assumption. -/
namespace DeepThought.ScatterVotes
open ScatterGate Finset
noncomputable section

variable {ι : Type}

def encode (b : ι → Bool) : Vec ι := fun i => if b i then 1 else -1

variable [Fintype ι]

def positives (b : ι → Bool) : ℕ := (univ.filter (fun i => b i = true)).card

def flips (b c : ι → Bool) : ℕ := (univ.filter (fun i => b i ≠ c i)).card

theorem flips_symm (b c : ι → Bool) : flips b c = flips c b := by
  unfold flips
  simp only [ne_comm (a := b _) (b := c _)]

/-- Each changed coordinate can remove at most one positive vote. -/
theorem lost_votes (b c : ι → Bool) : positives b ≤ positives c + flips b c := by
  classical
  unfold positives flips
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  have h := (mem_filter.mp hi).2
  by_cases e : b i = c i
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _, e.symm.trans h⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _, e⟩))

variable [Nonempty ι]

theorem tally (b : ι → Bool) :
    (Fintype.card ι : ℝ) * avg (encode b) = 2 * (positives b : ℝ) - Fintype.card ι := by
  have e (i : ι) : encode b i = 2 * (if b i = true then (1 : ℝ) else 0) - 1 := by
    cases h : b i <;> norm_num [encode, h]
  rw [card_avg]
  simp only [e, sum_sub_distrib, ← mul_sum, ← sum_filter]
  simp [positives]

private theorem card_pos : 0 < (Fintype.card ι : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)

theorem majority (b : ι → Bool) : 0 < avg (encode b) ↔ Fintype.card ι < 2 * positives b := by
  rw [← mul_lt_mul_iff_right₀ (card_pos (ι := ι)), mul_zero, tally, sub_pos]
  exact_mod_cast Iff.rfl

theorem minority (b : ι → Bool) : avg (encode b) < 0 ↔ 2 * positives b < Fintype.card ι := by
  rw [← mul_lt_mul_iff_right₀ (card_pos (ι := ι)), mul_zero, tally, sub_neg]
  exact_mod_cast Iff.rfl

theorem tie (b : ι → Bool) : avg (encode b) = 0 ↔ 2 * positives b = Fintype.card ι := by
  rw [← mul_right_inj' (card_pos (ι := ι)).ne', mul_zero, tally, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- A strict excess of more than twice the error budget forces the same
nonzero sign after any set of at most k changes. -/
theorem robust {b c : ι → Bool} {k : ℕ} (hk : flips b c ≤ k)
    (gap : 2 * (k : ℝ) < |2 * (positives b : ℝ) - Fintype.card ι|) :
    0 < avg (encode b) * avg (encode c) := by
  have l := lost_votes b c
  have r := lost_votes c b
  rw [flips_symm c b] at r
  rcases lt_abs.mp gap with h | h
  · have hp : Fintype.card ι + 2 * k < 2 * positives b := by
      exact_mod_cast (show (Fintype.card ι : ℝ) + 2 * k < 2 * (positives b : ℝ) by linarith)
    exact mul_pos ((majority b).mpr (by omega)) ((majority c).mpr (by omega))
  · have hn : 2 * positives b + 2 * k < Fintype.card ι := by
      exact_mod_cast (show 2 * (positives b : ℝ) + 2 * k < (Fintype.card ι : ℝ) by linarith)
    exact mul_pos_of_neg_of_neg ((minority b).mpr (by omega)) ((minority c).mpr (by omega))

def reversed [DecidableEq ι] (a : Bool) (s : Finset ι) : ι → Bool :=
  fun i => if i ∈ s then !a else a

/-- Starting from unanimity, the signed excess in favour of the original
bit is exactly the population size minus twice the number reversed. -/
theorem uniform_tally [DecidableEq ι] (a : Bool) (s : Finset ι) :
    (Fintype.card ι : ℝ) * ((if a then (1 : ℝ) else -1) * avg (encode (reversed a s))) =
      (Fintype.card ι : ℝ) - 2 * (s.card : ℝ) := by
  rw [mul_left_comm, tally]
  cases a
  · have h : positives (reversed false s) = s.card := by
      unfold positives
      congr 1
      ext i
      simp [reversed]
    simp [h]
  · have h : positives (reversed true s) = Fintype.card ι - s.card := by
      have e : univ.filter (fun i => reversed true s i = true) = univ \ s := by
        ext i
        simp [reversed]
      rw [positives, e, card_sdiff_of_subset (subset_univ _), card_univ]
    rw [h, Nat.cast_sub (card_le_univ _)]
    simp
    ring

theorem uniform [DecidableEq ι] (a : Bool) (s : Finset ι) :
    0 < (if a then (1 : ℝ) else -1) * avg (encode (reversed a s)) ↔
      2 * s.card < Fintype.card ι := by
  rw [← mul_lt_mul_iff_right₀ (card_pos (ι := ι)), mul_zero, uniform_tally, sub_pos]
  exact_mod_cast Iff.rfl

/-- Even on two voters, a deterministic rule invariant under voter
permutations cannot reverse its output on every globally reversed tie. -/
theorem tie_obstruction (resolve : (Bool → Bool) → Bool)
    (perm : ∀ (σ : Equiv.Perm Bool) (b : Bool → Bool), resolve (b ∘ σ) = resolve b)
    (flip : ∀ b : Bool → Bool, avg (encode b) = 0 →
      resolve (fun i => !(b i)) = !(resolve b)) : False := by
  let σ : Equiv.Perm Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  have ht : avg (encode (id : Bool → Bool)) = 0 := (tie _).mpr (by decide)
  have e : resolve id = !(resolve id) := (perm σ id).symm.trans (flip id ht)
  cases h : resolve id <;> simp [h] at e

end
end DeepThought.ScatterVotes
