import ObserverDiscrepancy
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
namespace DeepThought.ObserverSearch
open Real Finset

variable {d k : ℕ}
abbrev Sign (d : ℕ) := Fin d → Bool

def score (u : Fin d → ℝ) (s : Sign d) := ∑ i, if s i then u i else -u i

theorem moment (u : Fin d → ℝ) (a : ℝ) (norm : ∑ i, u i ^ 2 ≤ 1) :
    ∑ s : Sign d, exp (a * score u s) ≤ (2:ℝ)^d * exp (a^2/2) := by
  let f := fun (i : Fin d) (b : Bool) => exp (a * (if b then u i else -u i))
  have entry (i : Fin d) : ∑ b, f i b ≤ 2 * exp (a^2/2 * u i^2) := by
    have h := cosh_le_exp_half_sq (a*u i)
    rw [cosh_eq, show (a*u i)^2/2 = a^2/2 * u i^2 by ring] at h
    simp [f]
    linarith
  have prod : ∑ s : Sign d, exp (a * score u s) = ∏ i, ∑ b, f i b := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro s _
    rw [score, mul_sum, Real.exp_sum]
  rw [prod]
  apply le_trans (prod_le_prod₀ (fun i _ => sum_nonneg (fun b _ => (exp_pos _).le))
    (fun i _ => entry i))
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_of_le_one_right (by positivity) norm)) (by positivity)

theorem search (u : Fin k → Fin d → ℝ) (a : ℝ) (ha : 0 < a)
    (norm : ∀ j, ∑ i, u j i ^ 2 ≤ 1) (few : 2*(k:ℝ) < exp (a^2/2)) :
    ∃ s : Sign d, ∀ j, |score (u j) s| < a := by
  let cost := fun (s : Sign d) (j : Fin k) =>
    exp (a * score (u j) s) + exp (-a * score (u j) s)
  have upper (j : Fin k) : ∑ s, cost s j ≤ 2 * ((2:ℝ)^d * exp (a^2/2)) := by
    have h := moment (u j) (-a) (norm j)
    rw [neg_sq] at h
    unfold cost
    rw [sum_add_distrib]
    linarith [moment (u j) a (norm j)]
  by_contra! miss
  have lower (s : Sign d) : exp (a^2) ≤ ∑ j, cost s j := by
    obtain ⟨j,hj⟩ := miss s
    apply le_trans _ (single_le_sum (f := cost s)
      (fun i _ => add_nonneg (exp_pos _).le (exp_pos _).le) (mem_univ j))
    unfold cost
    rcases le_total 0 (score (u j) s) with h|h
    · rw [abs_of_nonneg h] at hj
      exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by nlinarith)) (exp_pos _).le
    · rw [abs_of_nonpos h] at hj
      exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by nlinarith))
  have b := sum_le_sum (s := univ) (fun s _ => lower s)
  rw [sum_comm (f := cost)] at b
  have z := b.trans (sum_le_sum (fun i _ => upper i))
  simp [Sign] at z
  have e : exp (a^2) = exp (a^2/2)*exp (a^2/2) := by
    rw [← exp_add]; congr 1; ring
  rw [e] at z
  have m := mul_lt_mul_of_pos_right few (by positivity : 0 < (2:ℝ)^d * exp (a^2/2))
  nlinarith

end DeepThought.ObserverSearch
