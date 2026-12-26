import Mathlib
namespace DeepThought.ArrowCommit
open Finset
noncomputable section

-- Positive sums over assignments with one outgoing edge at each live state.
theorem forestBound {ι S : Type} [Fintype S] (A : Finset ι)
    (p q : ι → S → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hp : ∀ i s, 0 ≤ p i s) (hq : ∀ i s, 0 ≤ q i s)
    (cap : ∀ i s, p i s ≤ L * q i s) :
    (∑ i ∈ A, ∏ s, p i s) ≤ L^Fintype.card S * ∑ i ∈ A, ∏ s, q i s := by
  classical
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have bound (B : Finset S) : (∏ s ∈ B, p i s) ≤ ∏ s ∈ B, L * q i s := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert s B hs ih =>
      rw [prod_insert hs,prod_insert hs]
      exact mul_le_mul (cap i s) ih (prod_nonneg fun t _ => hp i t)
        (mul_nonneg hL (hq i s))
  simpa only [prod_mul_distrib,prod_const,card_univ] using bound univ

theorem odds (a b u v K : ℝ) (hu : 0 < u) (hv : 0 < v)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (left : (1-a)*u ≤ K*(b*v)) (right : (1-b)*v ≤ K*(a*u)) :
    (1-a)*(1-b) ≤ K^2*(a*b) := by
  have h := mul_le_mul left right (mul_nonneg (sub_nonneg.mpr hb) hv.le)
    ((mul_nonneg (sub_nonneg.mpr ha) hu.le).trans left)
  apply le_of_mul_le_mul_right _ (mul_pos hu hv)
  convert h using 1 <;> ring

theorem errorFloor (a b K : ℝ) (hK : 1 ≤ K)
    (h : (1-a)*(1-b) ≤ K^2*(a*b)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1/(1+K) ≤ (a+b)/2 := by
  have avg : 1 ≤ a+b+(K^2-1)*((a+b)/2)^2 := by
    have d := mul_nonneg (show 0 ≤ K^2-1 by nlinarith) (sq_nonneg (a-b))
    nlinarith
  apply (div_le_iff₀ (by linarith : 0 < 1+K)).mpr
  by_contra! e
  have d := mul_pos (sub_pos.mpr e) (show 0 < 1+(K-1)*((a+b)/2) by
    have := mul_nonneg (sub_nonneg.mpr hK) (show 0 ≤ (a+b)/2 by linarith)
    linarith)
  nlinarith

theorem walk (p t : ℝ) (h : p*t = 1-p) (k : ℕ) :
    p*t^(k+2) + (1-p)*t^k = t^(k+1) := by
  rw [pow_succ, pow_succ]
  linear_combination (t^k * (t-1)) * h

end
end DeepThought.ArrowCommit
