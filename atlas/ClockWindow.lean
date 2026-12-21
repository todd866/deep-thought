import Mathlib
import ClockMean
namespace DeepThought.ClockWindow
open DeepThought.ClockCompletion DeepThought.DyadicClock DeepThought.ClockMean
noncomputable section

-- Width is r+1. The first index is s+1, so zero is always excluded.
def block (k d s r : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (r+1), error d (fun _ => 0) (move dial k (s+n+1) bank)

def peak (d : ℕ) : ℝ := ∑ i ∈ Finset.range d, 4 / ((i:ℝ)+1)

private theorem counts (k d s r : ℕ) :
    block k d s r = ∑ i ∈ Finset.range d,
      ((↑((s+(r+1))/dial (i+1)):ℝ) - ↑(s/dial (i+1))) * (4/((i:ℝ)+1)) := by
  have h := total k d (s+(r+1))
  rw [Finset.sum_range_add, total] at h
  unfold block
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  exact eq_sub_of_add_eq' h

theorem cap (s r p : ℕ) (hp : 0 < p) :
    (s+(r+1))/p ≤ s/p + (r/p + 1) := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hp, Nat.succ_mul, Nat.add_mul, Nat.add_mul, one_mul]
  have a := Nat.div_add_mod s p
  have b := Nat.div_add_mod r p
  rw [Nat.mul_comm p] at a b
  have := Nat.mod_lt s hp
  have := Nat.mod_lt r hp
  omega

theorem hits (s r p : ℕ) (hp : 0 < p) (h : p ∣ s+1) :
    (s+(r+1))/p = s/p + (r/p + 1) := by
  have e : (s+1)/p = s/p + 1 := by simp [Nat.succ_div,h]
  obtain ⟨q,hq⟩ := h
  rw [hq,Nat.mul_div_cancel_left _ hp] at e
  rw [show s+(r+1) = r+p*q by omega,Nat.add_mul_div_left _ _ hp]
  omega

def ceilingLoss (k d r : ℕ) := peak d +
  ∑ n ∈ Finset.range r, error d (fun _ => 0) (move dial k (n+1) bank)

theorem upper (k d s r : ℕ) :
    block k d s r ≤ ceilingLoss k d r := by
  unfold ceilingLoss peak
  rw [counts,total,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have a := cap s r (dial (i+1)) (by unfold dial; omega)
  have b : (↑((s+(r+1))/dial (i+1)):ℝ) ≤ ↑(s/dial (i+1)) + (↑(r/dial (i+1))+1) := by
    exact_mod_cast a
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem aligned (k d s r : ℕ) (h : ∀ i < d, dial (i+1) ∣ s+1) :
    block k d s r = ceilingLoss k d r := by
  unfold ceilingLoss peak
  rw [counts,total,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hits s r _ (by unfold dial; omega) (h i (Finset.mem_range.mp hi))]
  push_cast
  ring

theorem maximumLoss (k d r : ℕ) :
    IsGreatest (Set.range (fun s => block k d s r)) (ceilingLoss k d r) := by
  constructor
  · refine ⟨(dial d).factorial - 1,aligned _ _ _ _ ?_⟩
    intro i hi
    rw [Nat.sub_add_cancel (Nat.factorial_pos _)]
    exact Nat.dvd_factorial (by unfold dial; omega) (by unfold dial; omega)
  · rintro _ ⟨s,rfl⟩
    exact upper k d s r

theorem sandwich (k d r : ℕ) :
    peak d ≤ ceilingLoss k d r ∧ ceilingLoss k d r ≤ peak d + r * (8/3) := by
  unfold ceilingLoss
  constructor
  · apply le_add_of_nonneg_right
    unfold error
    positivity
  · apply add_le_add_right
    by_cases h : r = 0
    · simp [h]
    · have a := (div_le_iff₀ (by positivity : (0:ℝ)<r)).mp (average k d r (by omega))
      rwa [mul_comm] at a
end
end DeepThought.ClockWindow
