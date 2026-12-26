import Mathlib
namespace DeepThought.BatchClock
open Finset
open scoped Classical
noncomputable section

variable {A : Type*} (B : ℕ) (c : ℕ → ℤ) (p q : ℤ)

/-- Reward p+q per growth edge, with a charge for the actual discarded set. -/
def earn (a b : Finset A) : ℤ :=
  (if a ⊂ b then p+q else 0) - c (a \ b).card

def allowed (a b : Finset A) : Prop :=
  (a ⊂ b ∧ b.card = a.card+1) ∨
  (b ⊆ a ∧ c (a \ b).card + q = p*(a \ b).card)

def gap (a b : Finset A) : ℤ :=
  q + p*((b.card:ℤ)-a.card) - earn c p q a b

theorem local_gap (hp : 0 < p) (free : c 0 = 0)
    (price : ∀ d ≤ B, p*d ≤ c d + q)
    (a b : Finset A) (cap : a.card ≤ B) :
    0 ≤ gap c p q a b ∧ (gap c p q a b = 0 ↔ allowed c p q a b) := by
  unfold gap earn allowed
  by_cases h : a ⊂ b
  · have t := card_lt_card h
    have hn : ¬ b ⊆ a := h.2
    rw [ite_eq_left h, sdiff_eq_empty_iff_subset.mpr h.1, card_empty, free]
    have strict := fun hh : a.card+1 < b.card =>
      mul_pos hp (show 0 < (b.card:ℤ)-a.card-1 by omega)
    by_cases e : a.card+1 < b.card
    · have := strict e
      constructor
      · linarith
      · exact iff_of_false (by linarith) (by rintro (⟨_, he⟩ | ⟨hs, _⟩) <;> first | exact hn hs | omega)
    · have eq : (b.card:ℤ)-a.card = 1 := by omega
      rw [eq]
      exact ⟨by linarith, iff_of_true (by ring) (.inl ⟨h, by omega⟩)⟩
  · rw [ite_eq_right h]
    have u := price (a \ b).card (le_trans (card_le_card sdiff_subset) cap)
    have v := card_sdiff_add_card_inter a b
    by_cases s : b ⊆ a
    · rw [inter_eq_right.mpr s] at v
      have e : (b.card:ℤ)-a.card = -((a \ b).card:ℤ) := by omega
      rw [e, mul_neg]
      simp only [h, s, false_and, true_and, false_or]
      omega
    · have lt : (a ∩ b).card < b.card := card_lt_card
        ⟨inter_subset_right, fun l => s (Subset.trans l inter_subset_left)⟩
      have z := mul_pos hp (show 0 < (b.card:ℤ)-a.card+(a \ b).card by omega)
      exact ⟨by linarith, iff_of_false (by linarith) (by tauto)⟩

variable (R : ℕ → Finset A) (m : ℕ)
def revenue := ∑ i ∈ range m, earn c p q (R i) (R (i+1))

theorem balance (close : R m = R 0) :
    ∑ i ∈ range m, gap c p q (R i) (R (i+1)) = m*q - revenue c p q R m := by
  simp only [gap, revenue, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul]
  have h := sum_range_sub (fun i => ((R i).card : ℤ)) m
  rw [close, sub_self, sum_sub_distrib] at h
  rw [h]
  ring

theorem optimum (hp : 0 < p) (free : c 0 = 0)
    (price : ∀ d ≤ B, p*d ≤ c d + q) (close : R m = R 0)
    (cap : ∀ i, (R i).card ≤ B) :
    revenue c p q R m ≤ m*q ∧ (revenue c p q R m = m*q ↔
      ∀ i < m, allowed c p q (R i) (R (i+1))) := by
  have h := fun i => local_gap B c p q hp free price (R i) (R (i+1)) (cap i)
  constructor
  · have t := sum_nonneg (s := range m) (fun i _ => (h i).1)
    rw [balance c p q R m close] at t
    omega
  · rw [eq_comm, ← sub_eq_zero, ← balance c p q R m close,
      sum_eq_zero_iff_of_nonneg (fun i _ => (h i).1)]
    simp only [mem_range, fun i => (h i).2]

theorem phase (k : ℕ) (cap : ∀ i, (R i).card ≤ B)
    (unique : ∀ d ≤ B, c d + q = p*d → d = k)
    (steps : ∀ i < m, allowed c p q (R i) (R (i+1))) (i : ℕ) (hi : i ≤ m) :
    (R i).card % (k+1) = ((R 0).card+i) % (k+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step : (R (i+1)).card % (k+1) = ((R i).card+1) % (k+1) := by
      rcases steps i hi with h|h
      · rw [h.2]
      · have d := unique _ (le_trans (card_le_card sdiff_subset) (cap i)) h.2
        have t := card_sdiff_add_card_inter (R i) (R (i+1))
        rw [inter_eq_right.mpr h.1, d] at t
        rw [show (R i).card+1 = (R (i+1)).card+(k+1) by omega, Nat.add_mod_right]
    rw [step, ← Nat.mod_add_mod, ih (by omega), Nat.mod_add_mod, Nat.add_assoc]

theorem quadratic (k d : ℕ) :
    2*(k:ℤ)*d ≤ (d:ℤ)^2 + (k:ℤ)^2 ∧
    ((d:ℤ)^2 + (k:ℤ)^2 = 2*(k:ℤ)*d ↔ d = k) := by
  constructor
  · nlinarith [sq_nonneg ((d:ℤ)-k)]
  · constructor
    · intro h
      have z : ((d:ℤ)-k)^2 = 0 := by linarith
      have := sq_eq_zero_iff.mp z
      omega
    · rintro rfl
      ring

theorem quadratic_clock (k : ℕ) (hk : 0 < k) (close : R m = R 0)
    (cap : ∀ i, (R i).card ≤ B)
    (sat : revenue (fun d => (d:ℤ)^2) (2*k) ((k:ℤ)^2) R m = m*(k:ℤ)^2) :
    ∀ i ≤ m, (R i).card % (k+1) = ((R 0).card+i) % (k+1) := by
  have h := optimum B (fun d => (d:ℤ)^2) (2*k) ((k:ℤ)^2) R m (by omega)
    (by simp) (fun d _ => (quadratic k d).1) close cap
  exact phase B _ _ _ R m k cap (fun d _ => (quadratic k d).2.mp) (h.2.mp sat)

/-- At the reward between adjacent regimes the supporting line touches twice. -/
theorem tie_price (k d : ℕ) :
    (2*(k:ℤ)+1)*d ≤ (d:ℤ)^2 + (k:ℤ)*(k+1) ∧
    ((d:ℤ)^2 + (k:ℤ)*(k+1) = (2*(k:ℤ)+1)*d ↔ d = k ∨ d = k+1) := by
  have e : (d:ℤ)^2 + (k:ℤ)*(k+1) - (2*(k:ℤ)+1)*d =
      ((d:ℤ)-k)*((d:ℤ)-k-1) := by ring
  constructor
  · rw [← sub_nonneg, e]
    by_cases h : d ≤ k
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  · rw [← sub_eq_zero, e, mul_eq_zero]
    omega

/-- A single phase readout of records must respect both return lengths. -/
theorem incompatible_returns {X : Type*} (f : X → ℕ) (x y : ℕ → X)
    (k n : ℕ) (cx : x (k+1) = x 0) (cy : y (k+2) = y 0)
    (hx : f (x (k+1)) ≡ f (x 0) + (k+1) [MOD n])
    (hy : f (y (k+2)) ≡ f (y 0) + (k+2) [MOD n]) : n = 1 := by
  rw [cx] at hx
  rw [cy] at hy
  have a : 0 ≡ k+1 [MOD n] := Nat.ModEq.add_left_cancel'
    (f (x 0)) (by simpa using hx)
  have b : 0 ≡ k+2 [MOD n] := Nat.ModEq.add_left_cancel'
    (f (y 0)) (by simpa using hy)
  have u := Nat.modEq_zero_iff_dvd.mp a.symm
  have v := Nat.modEq_zero_iff_dvd.mp b.symm
  have w := Nat.dvd_sub v u
  rw [show k+2-(k+1) = 1 by omega] at w
  exact Nat.eq_one_of_dvd_one w

end
end DeepThought.BatchClock
