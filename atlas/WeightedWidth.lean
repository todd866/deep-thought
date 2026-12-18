import Mathlib

namespace DeepThought.WeightedWidth

/-- A weighted shortfall gives every channel a positive radius. -/
theorem allChannels {d : ℕ} (w r : Fin d → ℝ) (c : ℝ)
    (hw : ∀ j, 1 ≤ w j) (hr : ∀ j, r j ≤ 1)
    (budget : ∑ j, w j * (1 - r j) ≤ 1 - c / 2) (j : Fin d) :
    c / 2 ≤ r j := by
  have h := Finset.single_le_sum
    (f := fun i => w i * (1 - r i))
    (fun i _ => mul_nonneg (by linarith [hw i]) (by linarith [hr i]))
    (Finset.mem_univ j)
  nlinarith [hw j, hr j]

/-- A small mean loss forces positive mass just below the old score. -/
theorem coverage {c p a g : ℝ} (hc : 0 < c) (hp : 0 ≤ p)
    (ha : 0 < a) (hg : g ≤ a)
    (mean : (1 - p) * (g + c * a / 4) ≤ g) :
    c / (4 + c) ≤ p := by
  apply (div_le_iff₀ (by linarith : 0 < 4 + c)).mpr
  apply le_of_mul_le_mul_right _ ha
  nlinarith [mul_le_mul_of_nonneg_left hg hp]

theorem weightedBudget {d : ℕ} (δ : Fin d → ℝ) (c : ℝ) (hd : 0 < d)
    (pos : ∀ j, 0 < δ j) (total : ∑ j, δ j ≤ 1 - c) :
    ∑ j, (1 + c / (4 * d * δ j)) * δ j ≤ 1 - 3 * c / 4 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have eq (j : Fin d) : (1 + c / (4 * d * δ j)) * δ j = δ j + c / (4 * d) := by
    have := pos j
    field_simp
  simp_rw [eq]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have h : (d : ℝ) * (c / (4 * d)) = c / 4 := by field_simp
  linarith

theorem slowRound (M : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (budget : M m - M 0 ≤ 1) :
    ∃ i < m, M (i+1) - M i ≤ 1 / (m : ℝ) := by
  by_contra! h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have bound := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne')
    (fun i hi => h i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub M, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one_div, div_self hm'.ne'] at bound
  exact (not_lt_of_ge budget) bound

end DeepThought.WeightedWidth
