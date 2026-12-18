import Mathlib

namespace DeepThought.PhaseCeiling

/-- Each affine coordinate has value one at its own vertex and is
nonnegative at the reflected, scaled vertex. -/
theorem coordinate (a c slope : ℝ) (vertex : c + slope = 1)
    (opposite : 0 ≤ c - a*slope) : a ≤ (1+a)*c := by
  rw [show slope = 1-c by linarith] at opposite
  linarith

theorem ceiling {n : ℕ} (a : ℝ) (c slope : Fin (n+1) → ℝ)
    (mass : ∑ i, c i = 1)
    (vertex : ∀ i, c i + slope i = 1)
    (opposite : ∀ i, 0 ≤ c i - a*slope i) :
    (n : ℝ)*a ≤ 1 := by
  have bound := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => coordinate a (c i) (slope i) (vertex i) (opposite i))
  rw [← Finset.mul_sum, mass, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at bound
  push_cast at bound
  linarith

/-- A node reached with mass p can write its own signal directly. -/
theorem directWrite (p r x y : ℝ) (circle : x^2 + y^2 = 1) :
    (p*(r*x))*x + (p*(r*y))*y = p*r := by
  linear_combination p*r * circle

/-- Test each negative barycentric slope against a reachable mixture.
The reach hypothesis only asks for scalar support in that direction. -/
theorem supportBound {n : ℕ} (a : ℝ) (c : Fin (n+1) → ℝ)
    (slope : Fin (n+1) → Fin (n+1) → ℝ)
    (mass : ∑ i, c i = 1)
    (vertex : ∀ i, c i + slope i i = 1)
    (valid : ∀ i s, 0 ≤ c i + slope i s)
    (reach : ∀ i, ∃ p : Fin (n+1) → ℝ, (∀ s, 0 ≤ p s) ∧
        (∑ s, p s) = 1 ∧ (∑ s, p s * slope i s) ≤ -a * slope i i) :
    (n : ℝ)*a ≤ 1 := by
  apply ceiling a c (fun i => slope i i) mass vertex
  intro i
  obtain ⟨p,hp,one,bound⟩ := reach i
  have h := Finset.sum_nonneg (s := Finset.univ)
    (fun s _ => mul_nonneg (hp s) (valid i s))
  simp_rw [mul_add] at h
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, one] at h
  linarith

end DeepThought.PhaseCeiling
