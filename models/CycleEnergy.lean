import CycleDrive
import Mathlib.Analysis.SpecificLimits.Basic

/-! For classical rotors, dividing kinetic energy by 2π² gives inertia
times squared turns per unit time. Block j shares inertia 2⁻ʲ equally
among its p+1 members. This assumes arbitrarily small member inertias.
No drive, readout or dissipation costs are included. -/
namespace DeepThought.CycleEnergy
open CycleBlock CycleDrive
noncomputable section

def inertia (j p : ℕ) : ℝ := (1/2 : ℝ)^j / (p+1)

def cost (j p : ℕ) (b : Bool) (y : Fin (p+1) → ℝ) : ℝ :=
  ∑ i, inertia j p * rate p b y i ^ 2

theorem cost_bounds (j p : ℕ) (b : Bool) (y : Fin (p+1) → ℝ) (bound : ∀ i, |y i| ≤ 1) :
    0 ≤ cost j p b y ∧ cost j p b y ≤ 9 * (1/2 : ℝ)^j := by
  have pos : 0 < inertia j p := by unfold inertia; positivity
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg pos.le (sq_nonneg _))
  · calc
      cost j p b y ≤ ∑ _i : Fin (p+1), inertia j p * 9 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ pos.le
        have h := sq_le_sq.mpr (show |rate p b y i| ≤ |(3 : ℝ)| by
          simpa using speed b y bound i)
        norm_num at h
        exact h
      _ = 9 * (1/2 : ℝ)^j := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one, inertia]
        field_simp

private theorem geometric : HasSum (fun j : ℕ => (1/2 : ℝ)^j) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num

/-- The bound is uniform in the block sizes, signs and bounded inputs. -/
theorem budget (p : ℕ → ℕ) (b : ℕ → Bool) (y : (j : ℕ) → Fin (p j+1) → ℝ)
    (bound : ∀ j i, |y j i| ≤ 1) :
    Summable (fun j => cost j (p j) (b j) (y j)) ∧
      (∑' j, cost j (p j) (b j) (y j)) ≤ 18 := by
  have h := fun j => cost_bounds j (p j) (b j) (y j) (bound j)
  have cap := geometric.mul_left 9
  have hs := Summable.of_nonneg_of_le (fun j => (h j).1) (fun j => (h j).2) cap.summable
  refine ⟨hs, ?_⟩
  exact (hs.tsum_le_tsum (fun j => (h j).2) cap.summable).trans (by rw [cap.tsum_eq]; norm_num)

def testInput (p : ℕ) (i : Fin (p+1)) : ℝ := if i = Fin.last p then 0 else 1

theorem test_input (p : ℕ) (hp : 1 ≤ p) :
    testInput p 0 = 1 ∧ testInput p (Fin.last p) = 0 ∧ ∀ i, |testInput p i| ≤ 1 := by
  have first : (0 : Fin (p+1)) ≠ Fin.last p := by
    intro e
    have h := congrArg Fin.val e
    rw [Fin.val_zero, Fin.val_last] at h
    omega
  refine ⟨by simp [testInput, first], by simp [testInput], ?_⟩
  intro i
  unfold testInput
  split <;> simp

/-- The rates are p−1 copies of 1, then 2, then either 1 or −1. -/
theorem test_cost (j p : ℕ) (b : Bool) (hp : 1 ≤ p) :
    cost j p b (testInput p) = inertia j p * (p + 4) := by
  cases p with
  | zero => omega
  | succ n =>
    have first := (test_input (n+1) hp).1
    have ordinary (i : Fin n) :
        rate (n+1) b (testInput (n+1)) i.castSucc.castSucc = 1 := by
      rw [other_rate, Fin.succ_castSucc]
      norm_num [testInput, Fin.castSucc_ne_last]
    rw [cost, ← Finset.mul_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    apply congrArg (inertia j (n+1) * ·)
    simp only [ordinary, other_rate, last_rate, Fin.succ_last, first]
    cases b <;> simp [testInput, Fin.castSucc_ne_last] <;> ring

def testTotal (p : ℕ → ℕ) (b : ℕ → Bool) : ℝ :=
  ∑' j, cost j (p j) (b j) (testInput (p j))

/-- This drive has positive energy independent of the sign sequence. -/
theorem test_total (p : ℕ → ℕ) (hp : ∀ j, 2 ≤ p j) (a b : ℕ → Bool) :
    2 < testTotal p a ∧ testTotal p a ≤ 4 ∧ testTotal p a = testTotal p b := by
  have h (j : ℕ) : 1 ≤ p j := le_trans (by decide) (hp j)
  have hs := (budget p a (fun j => testInput (p j))
    (fun j => (test_input (p j) (h j)).2.2)).1
  have bounds (j : ℕ) :
      (1/2 : ℝ)^j < cost j (p j) (a j) (testInput (p j)) ∧
      cost j (p j) (a j) (testInput (p j)) ≤ 2 * (1/2 : ℝ)^j := by
    rw [test_cost _ _ _ (h j), inertia, div_mul_eq_mul_div]
    have pos : (0 : ℝ) < (p j : ℝ) + 1 := by positivity
    have two : (2 : ℝ) ≤ p j := by exact_mod_cast hp j
    constructor
    · rw [lt_div_iff₀ pos]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
    · rw [div_le_iff₀ pos, mul_comm (2 : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  unfold testTotal
  refine ⟨?_, ?_, ?_⟩
  · have lt := geometric.summable.tsum_lt_tsum (fun j => (bounds j).1.le) (bounds 0).1 hs
    rwa [geometric.tsum_eq] at lt
  · have cap := geometric.mul_left 2
    exact (hs.tsum_le_tsum (fun j => (bounds j).2) cap.summable).trans (by
      rw [cap.tsum_eq]; norm_num)
  · apply tsum_congr
    intro j
    rw [test_cost _ _ _ (h j), test_cost _ _ _ (h j)]

end
end DeepThought.CycleEnergy
