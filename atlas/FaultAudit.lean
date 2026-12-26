import Mathlib
namespace DeepThought.FaultAudit
open Real Finset
noncomputable section

theorem fairCost (z : ℝ) (hz : z^2 ≤ 1/2) :
    -log (1-z^2)/2 ≤ z^2 := by
  have hp : 0 < 1-z^2 := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have e : (1-z^2)⁻¹ ≤ 1+2*z^2 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz)]
  linarith

theorem independentCharge {I : Type} [Fintype I] (p z : I → ℝ) (n b : ℝ)
    (hn : 0 ≤ n) (hp : ∀ i, 0 ≤ p i) (hz : ∀ i, (z i)^2 ≤ 1/2)
    (h : ∑ i, p i * (z i)^2 ≤ b) :
    n * (∑ i, p i * (-log (1-(z i)^2)/2)) ≤ n*b := by
  apply mul_le_mul_of_nonneg_left _ hn
  exact le_trans (sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (fairCost (z i) (hz i)) (hp i))) h

theorem budget (x y t u : ℝ) (hu : 0 < u) (sep : 1/3 ≤ x+y)
    (a : 2*x^2 ≤ t/(100000*u)) (b : 2*y^2 ≤ t/(100000*u)) :
    (100000/18)*u ≤ t := by
  have h : 1/18 ≤ t/(100000*u) := by
    nlinarith [sq_nonneg (x-y), sq_nonneg (x+y-1/3)]
  linarith [(le_div_iff₀ (by positivity : 0 < 100000*u)).mp h]

theorem mainMass (s : ℝ) (h : 0 ≤ s) (hs : s ≤ 1/10) :
    4/5 ≤ (9/10)/(1+s) := by
  rw [le_div_iff₀ (by linarith : 0 < 1+s)]
  linarith

theorem second (w t : ℝ) (hw : w ≤ 1/40) (ht : t ≤ 32/10000000) :
    w*(1/100)^2+t ≤ 1/100000 := by
  linarith

end
end DeepThought.FaultAudit
