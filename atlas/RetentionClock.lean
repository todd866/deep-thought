import Mathlib
namespace DeepThought.RetentionClock
open Finset
open scoped Classical
noncomputable section

variable {A : Type*} (B : ℕ) (R : ℕ → Finset A) (m : ℕ)

def gain (a b : Finset A) : ℤ := if a ⊂ b then 1 else 0
def ideal (a b : Finset A) : Prop :=
  (a ⊂ b ∧ b.card = a.card + 1) ∨ (a.card = B ∧ b.card = 0)
def slack (a b : Finset A) : ℤ :=
  B + ((b.card : ℤ) - a.card) - ((B : ℤ)+1)*gain a b

theorem edge (a b : Finset A) (h : a.card ≤ B) :
    0 ≤ slack B a b ∧ (slack B a b = 0 ↔ ideal B a b) := by
  by_cases e : a ⊂ b
  · have t := card_lt_card e
    simp only [slack, gain, ideal, ite_true, mul_one, e, true_and]
    omega
  · simp only [slack, gain, ideal, ite_false, mul_zero, e, false_and, false_or]
    omega

def score := ∑ i ∈ range m, gain (R i) (R (i+1))
def backward := ∑ i ∈ range m, gain (R (i+1)) (R i)
def deficit : ℤ := (B : ℤ)*m - ((B : ℤ)+1)*score R m

theorem account (close : R m = R 0) :
    ∑ i ∈ range m, slack B (R i) (R (i+1)) = deficit B R m := by
  simp only [slack, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
    card_range, nsmul_eq_mul, deficit, score]
  have h := sum_range_sub (fun i => ((R i).card : ℤ)) m
  rw [close, sub_self, sum_sub_distrib] at h
  rw [h]
  ring

theorem defects (close : R m = R 0) (cap : ∀ i, (R i).card ≤ B) :
    ((range m).filter (fun i => ¬ ideal B (R i) (R (i+1)))).card ≤ deficit B R m := by
  rw [← account B R m close, ← sum_boole]
  apply sum_le_sum
  intro i _
  have h := edge B _ (R (i+1)) (cap i)
  split <;> grind

theorem optimal (close : R m = R 0) (cap : ∀ i, (R i).card ≤ B) :
    deficit B R m = 0 ↔ ∀ i < m, ideal B (R i) (R (i+1)) := by
  rw [← account B R m close, sum_eq_zero_iff_of_nonneg
    (fun i _ => (edge B _ (R (i+1)) (cap i)).1)]
  simp only [mem_range, fun i => (edge B _ (R (i+1)) (cap i)).2]

theorem margin :
    ((B:ℤ)+1)*(score R m - backward R m) ≥ ((B:ℤ)-1)*m - 2*deficit B R m := by
  have h : score R m + backward R m ≤ (m:ℤ) := by
    unfold score backward
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ _i ∈ range m, (1:ℤ) := by
        apply sum_le_sum
        intro i _
        unfold gain
        split <;> split
        · rename_i h k
          have := card_lt_card h
          have := card_lt_card k
          omega
        all_goals norm_num
      _ = _ := by simp
  unfold deficit
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ (B:ℤ)+1 by omega)]

theorem orientation (small : 2*deficit B R m < ((B:ℤ)-1)*m) :
    backward R m < score R m := by
  by_contra! h
  have q := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (B:ℤ)+1 by omega)
    (sub_nonpos.mpr h)
  linarith [margin B R m]

theorem bound (close : R m = R 0) (cap : ∀ i, (R i).card ≤ B) :
    ((B:ℤ)+1)*score R m ≤ (B:ℤ)*m := by
  have h := defects B R m close cap
  unfold deficit at h
  omega

theorem reverse_count (pos : 0 < B) (close : R m = R 0)
    (cap : ∀ i, (R i).card ≤ B) (sat : deficit B R m = 0) :
    ((B:ℤ)+1)*backward R m = m := by
  have total : score R m + backward R m = (m:ℤ) := by
    unfold score backward
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range m, (1:ℤ) := by
        apply sum_congr rfl
        intro i hi
        have step := (optimal B R m close cap).mp sat i (mem_range.mp hi)
        unfold gain
        rcases step with h | h
        · have t := h.1
          have u : ¬ R (i+1) ⊂ R i := fun w => by
            have := card_lt_card w
            omega
          simp [t, u]
        · have z := card_eq_zero.mp h.2
          have u : (R i).Nonempty := card_pos.mp (by omega)
          rw [z]
          simp [u]
      _ = _ := by simp
  unfold deficit at sat
  rw [show backward R m = (m:ℤ) - score R m by omega]
  linarith


theorem clock (cap : ∀ i, (R i).card ≤ B)
    (steps : ∀ i < m, ideal B (R i) (R (i+1))) (i j : ℕ) (endpt : i+j ≤ m) :
    (R (i+j)).card = ((R i).card+j) % (B+1) := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (cap i))]
  | succ j ih =>
    have h : (R (i+j+1)).card = ((R (i+j)).card+1) % (B+1) := by
      rcases steps (i+j) (by omega) with h | h
      · have := cap (i+j+1)
        rw [h.2, Nat.mod_eq_of_lt (by omega)]
      · rw [h.1, h.2, Nat.mod_self]
    rw [Nat.add_succ, h, ih (by omega), Nat.mod_add_mod, Nat.add_assoc]

end
end DeepThought.RetentionClock
