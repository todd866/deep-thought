import Mathlib
namespace DeepThought.FlowClock
open Finset
noncomputable section

/-- None writes a unit. Some v removes charge v through the shared channel. -/
def delta : Option ℝ → ℝ
  | none => 1
  | some v => -v

def payoff (k : ℕ) : Option ℝ → ℝ
  | none => (k:ℝ)^2 + 2*k
  | some v => -v^2

def loss (k : ℕ) : Option ℝ → ℝ
  | none => 0
  | some v => (v-k)^2

variable (k : ℕ) (u : ℕ → Option ℝ) (m : ℕ)

theorem local_account (a : Option ℝ) :
    payoff k a + loss k a = (k:ℝ)^2 + 2*k*delta a := by
  cases a <;> simp [payoff, loss, delta]
  ring

def stock (i : ℕ) := ∑ j ∈ range i, delta (u j)
def total := ∑ j ∈ range m, payoff k (u j)

theorem balance (closed : stock u m = 0) :
    total k u m + ∑ j ∈ range m, loss k (u j) = m*(k:ℝ)^2 := by
  unfold total
  unfold stock at closed
  rw [← sum_add_distrib]
  simp only [local_account, sum_add_distrib, ← mul_sum, closed, mul_zero,
    add_zero, sum_const, card_range, nsmul_eq_mul]

theorem optimum (closed : stock u m = 0) :
    total k u m ≤ m*(k:ℝ)^2 ∧
    (total k u m = m*(k:ℝ)^2 ↔ ∀ i < m, ∀ v, u i = some v → v = k) := by
  have h := balance k u m closed
  have nn : ∀ i ∈ range m, 0 ≤ loss k (u i) := by
    intro i _
    cases u i <;> simp [loss, sq_nonneg]
  have s := sum_nonneg nn
  constructor
  · linarith
  rw [show total k u m = m*(k:ℝ)^2 ↔ (∑ j ∈ range m, loss k (u j)) = 0 by
    constructor <;> intro <;> linarith, sum_eq_zero_iff_of_nonneg nn]
  simp only [mem_range]
  apply forall_congr'
  intro i
  cases u i <;> simp [loss, sub_eq_zero]

theorem tick (closed : stock u m = 0) (best : total k u m = m*(k:ℝ)^2)
    (i : ℕ) (hi : i ≤ m) :
    ∃ n : ℕ, stock u i + ((k:ℝ)+1)*n = i := by
  induction i with
  | zero => exact ⟨0, by simp [stock]⟩
  | succ i ih =>
    obtain ⟨n, hn⟩ := ih (by omega)
    have e : stock u (i+1) = stock u i + delta (u i) := sum_range_succ _ _
    rw [e]
    cases hu : u i with
    | none => exact ⟨n, by simp only [delta, Nat.cast_add, Nat.cast_one]; linarith⟩
    | some v =>
      have hv := (optimum k u m closed).2.mp best i hi v hu
      exact ⟨n+1, by simp only [delta, hv, Nat.cast_add, Nat.cast_one]; linarith⟩

theorem boundary (closed : stock u m = 0) (best : total k u m = m*(k:ℝ)^2)
    (i a b : ℕ) (hi : i ≤ m) (settled : (a:ℝ) + stock u i = b) :
    b % (k+1) = (a+i) % (k+1) := by
  obtain ⟨n, hn⟩ := tick k u m closed best i hi
  have e : b + (k+1)*n = a+i := by
    have t : (b:ℝ) + ((k:ℝ)+1)*n = a+i := by linarith
    exact_mod_cast t
  rw [← e, Nat.add_mul_mod_self_left]

theorem duration_divides (closed : stock u m = 0) (best : total k u m = m*(k:ℝ)^2) :
    k+1 ∣ m := by
  have e := boundary k u m closed best m 0 0 le_rfl (by simp [closed])
  exact Nat.dvd_of_mod_eq_zero (by simpa using e.symm)

/-- Heat above uniform flow is precisely the sum of squared deviations. -/
theorem heat (v : ℕ → ℝ) (t : ℕ) (ht : 0 < t) (d : ℝ)
    (amount : ∑ i ∈ range t, v i = d) :
    (∑ i ∈ range t, (v i)^2) = d^2/t + ∑ i ∈ range t, (v i-d/t)^2 := by
  have h : (t:ℝ) ≠ 0 := by positivity
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    amount, sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- A held record with t possible ages must distinguish min(t,k+1) phases. -/
theorem memory_lower (t start : ℕ) {S : Type*} [Fintype S]
    (tag : ℕ → S) (readout : S → ℕ)
    (correct : ∀ j < t, readout (tag j) = (start+j) % (k+1)) :
    min t (k+1) ≤ Fintype.card S := by
  let f : Fin (min t (k+1)) → S := fun j => tag j.val
  have inj : Function.Injective f := by
    intro i j h
    have a := lt_min_iff.mp i.isLt
    have b := lt_min_iff.mp j.isLt
    have e : start+i.val ≡ start+j.val [MOD k+1] := by
      change (start+i.val) % (k+1) = (start+j.val) % (k+1)
      rw [← correct i.val a.1, ← correct j.val b.1]
      exact congrArg readout h
    have g : i.val % (k+1) = j.val % (k+1) := Nat.ModEq.add_left_cancel' start e
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at g
    exact Fin.ext g
  simpa using Fintype.card_le_of_injective f inj

theorem memory_upper (t start : ℕ) (ht : 0 < t) :
    ∃ (tag : ℕ → Fin (min t (k+1))) (readout : Fin (min t (k+1)) → ℕ),
      ∀ j < t, readout (tag j) = (start+j) % (k+1) := by
  let n := min t (k+1)
  have hn : 0 < n := by unfold n; omega
  refine ⟨fun j => ⟨j % n, Nat.mod_lt _ hn⟩, fun s => (start+s.val) % (k+1), ?_⟩
  intro j hj
  change (start+j%n) % (k+1) = _
  unfold n
  by_cases h : t ≤ k+1
  · rw [min_eq_left h, Nat.mod_eq_of_lt hj]
  · rw [min_eq_right (by omega), Nat.add_mod_mod]

theorem heat_minimum (v : ℕ → ℝ) (t : ℕ) (ht : 0 < t) (d : ℝ)
    (amount : ∑ i ∈ range t, v i = d) :
    d^2/t ≤ (∑ i ∈ range t, (v i)^2) ∧
    ((∑ i ∈ range t, (v i)^2) = d^2/t ↔ ∀ i < t, v i = d/t) := by
  rw [heat v t ht d amount]
  have nn : ∀ i ∈ range t, 0 ≤ (v i-d/t)^2 := fun i _ => sq_nonneg _
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg nn)
  · rw [add_eq_left, sum_eq_zero_iff_of_nonneg nn]
    simp [sub_eq_zero]

end
end DeepThought.FlowClock
