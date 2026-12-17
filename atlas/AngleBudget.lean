import FarBootstrap
import Mathlib.Analysis.Real.Sqrt

namespace DeepThought.AngleBudget
open Set

/-- Algebra after the spatial estimate. Y is enstrophy, Z is squared
gradient norm, W the directional weight and p the near production. -/
theorem absorb (Y Z W p C v : ℝ) (hy : 0 < Y) (hz : 0 ≤ Z)
    (hw : 0 ≤ W) (hv : 0 < v) (hp : p ≤ C * Real.sqrt (W*Z*Y)) :
    (p-v*Z)/Y ≤ C^2/(4*v)*W := by
  rw [div_le_iff₀ hy, div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : 0 < 4*v)]
  rw [show W*Z*Y = (W*Y)*Z by ring, Real.sqrt_mul (by positivity)] at hp
  have h := sq_nonneg (C * Real.sqrt (W*Y) - 2*v*Real.sqrt Z)
  rw [sub_sq, mul_pow, mul_pow (2*v), Real.sq_sqrt (by positivity), Real.sq_sqrt hz] at h
  linarith [mul_le_mul_of_nonneg_left hp hv.le]

theorem compare (P W p w : ℝ → ℝ) (k : ℝ) (hp : P 0 = 0) (hw : W 0 = 0)
    (hd : ∀ s ≥ 0, HasDerivAt P (p s) s ∧ HasDerivAt W (w s) s ∧ p s ≤ k*w s) :
    ∀ s ≥ 0, P s ≤ k*W s := by
  have diff := fun s (hs : 0 ≤ s) => (hd s hs).1.sub ((hd s hs).2.1.const_mul k)
  have hanti : AntitoneOn (fun s => P s - k*W s) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s hs => (diff s hs).continuousAt.continuousWithinAt)
      (fun s hs => (diff s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have h0 : 0 ≤ s := interior_subset hs
        exact (diff s h0).deriv.le.trans (sub_nonpos.mpr (hd s h0).2.2))
  intro s hs
  have h := hanti (mem_Ici.2 (le_refl 0)) (mem_Ici.2 hs) hs
  simpa [hp, hw, sub_nonpos] using h

/-- W now denotes accumulated directional cost. -/
theorem obstruct (P F W p f w : ℝ → ℝ) (a b d D C k : ℝ)
    (hk : 0 ≤ k) (ha : k*a < 1/4) (hb : b ≤ 3/20) (hD : 0 ≤ D)
    (h0 : P 0 = 0) (hw : W 0 = 0)
    (hd : ∀ s ≥ 0, HasDerivAt P (p s) s ∧ HasDerivAt W (w s) s ∧ p s ≤ k*w s)
    (growth : ∀ s ≥ 0, s/4-C ≤ P s + F s)
    (low : ∀ s ≥ 0, W s ≤ a*s+d)
    (far : ∀ s ≥ 0, F s ≤ b*s)
    (der : ∀ s ≥ 0, HasDerivAt F (f s) s ∧ f s ≤ D * Real.exp (P s + F s - 2/5*s)) :
    False := by
  apply FarBootstrap.far_bootstrap_inconsistent P F f (k*a) b (k*d) D C hD ha
    (by linarith) growth _ far der
  intro s hs
  apply (compare P W p w k h0 hw hd s hs).trans
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (low s hs) hk

end DeepThought.AngleBudget
