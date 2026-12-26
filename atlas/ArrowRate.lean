import Mathlib
namespace DeepThought.ArrowRate
open Finset
noncomputable section

-- Finite mixtures compare to their most confusable pair.
theorem mixture {ι κ : Type} [Fintype ι] [Fintype κ]
    (p : ι → ℝ) (q : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    min (∑ i, p i) (∑ j, q j) ≤ ∑ i, ∑ j, Real.sqrt (p i * q j) := by
  have aux {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
      Real.sqrt (∑ i, f i) ≤ ∑ i, Real.sqrt (f i) := by
    have h (s : Finset α) : Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [sum_insert ha, sum_insert ha]
        have hs := sum_nonneg (s := s) (fun i _ => hf i)
        refine le_trans ?_ (add_le_add (le_refl (Real.sqrt (f a))) ih)
        apply (Real.sqrt_le_iff).mpr
        refine ⟨by positivity, ?_⟩
        nlinarith [Real.sq_sqrt (hf a), Real.sq_sqrt hs,
          mul_nonneg (Real.sqrt_nonneg (f a)) (Real.sqrt_nonneg (∑ i ∈ s, f i))]
    exact h univ
  have u := sum_nonneg (s := univ) (fun i _ => hp i)
  have v := sum_nonneg (s := univ) (fun i _ => hq i)
  calc
    _ ≤ Real.sqrt ((∑ i, p i) * (∑ j, q j)) := by
      apply Real.le_sqrt (le_min u v) (mul_nonneg u v) |>.mpr
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min u v) u
    _ ≤ (∑ i, Real.sqrt (p i)) * ∑ j, Real.sqrt (q j) := by
      rw [Real.sqrt_mul u]
      exact mul_le_mul (aux p hp) (aux q hq) (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [sum_mul]; simp only [mul_sum,Real.sqrt_mul (hp _)]

theorem tieMass {n : ℕ} (p : Fin n → ℝ) (h : ∑ i, p i = 1) :
    1 ≤ (n:ℝ) * ∑ i, (p i)^2 := by
  have e := Finset.sum_mul_sq_le_sq_mul_sq (s := univ) (fun _ : Fin n => (1:ℝ)) p
  simpa [h] using e

theorem crossover (y : ℝ) (hy : y < 1) :
    y ≤ (1+y^3)/2 ↔ y^2 + y ≤ 1 := by
  have eq : (1-y)*(1-(y^2+y)) = 1+y^3-2*y := by ring
  have h := mul_nonneg_iff_of_pos_left (b := 1-(y^2+y)) (sub_pos.mpr hy)
  rw [eq] at h
  constructor <;> intro e
  · have := h.mp (by linarith)
    linarith
  · have := h.mpr (by linarith)
    linarith

def sign (i : ℕ) : Bool := i%6 = 2 ∨ i%6 = 4 ∨ i%6 = 5

def miss (j : ℕ) := ((range 6).filter fun i => sign i ≠ sign (j+6-i)).card

theorem distances : (List.range 6).map miss = [2,2,4,2,2,6] := by decide
end
end DeepThought.ArrowRate
