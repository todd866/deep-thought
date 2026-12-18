import Mathlib

namespace DeepThought.PrivatePhase

/-- The two grid neighbours are at offsets -a and b from the input.
The unbiased direction has radial retention at least cos h. -/
theorem chord (a b h : ℝ) (gap : a + b = 2*h)
    (ha : 0 ≤ Real.sin a) (hb : 0 ≤ Real.sin b)
    (hs : 0 < Real.sin a + Real.sin b) (hoff : |a-h| < Real.pi/2) (hc : 0 ≤ Real.cos h) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      (1-p)*Real.sin (-a) + p*Real.sin b = 0 ∧
      Real.cos h ≤ (1-p)*Real.cos (-a) + p*Real.cos b := by
  let p := Real.sin a / (Real.sin a + Real.sin b)
  have cancel : (1-p)*Real.sin a = p*Real.sin b := by
    unfold p
    field_simp
    ring
  refine ⟨p, div_nonneg ha hs.le, (div_le_iff₀ hs).mpr (by linarith), ?_, ?_⟩
  · rw [Real.sin_neg]
    linarith
  rw [Real.cos_neg]
  let R := (1-p)*Real.cos a + p*Real.cos b
  have identity : R * Real.cos (a-h) = Real.cos h := by
    have u : Real.cos a * Real.cos (a-h) + Real.sin a * Real.sin (a-h) = Real.cos h := by
      rw [← Real.cos_sub, show a-(a-h) = h by ring]
    have v : Real.cos b * Real.cos (a-h) - Real.sin b * Real.sin (a-h) = Real.cos h := by
      rw [← Real.cos_add, show b+(a-h) = h by linarith]
    unfold R
    linear_combination (1-p)*u + p*v - Real.sin (a-h)*cancel
  have hr : 0 ≤ R := by
    have pos : 0 < Real.cos (a-h) := by
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> linarith [(abs_lt.mp hoff).1, (abs_lt.mp hoff).2]
    exact nonneg_of_mul_nonneg_left (identity.symm ▸ hc) pos
  exact identity.ge.trans (mul_le_of_le_one_right hr (Real.cos_le_one _))

/-- Barycentric coordinates of a small vector in the simplex with
vertices the coordinate vectors and the all-minus-one vector. -/
theorem simplex {n : ℕ} (x : Fin n → ℝ)
    (small : ∀ j, |x j| ≤ 1 / (2 * (n + 1 : ℝ))) :
    ∃ p : ℝ, ∃ q : Fin n → ℝ, 0 ≤ p ∧ (∀ j, 0 ≤ q j) ∧
      p + ∑ j, q j = 1 ∧ ∀ j, q j - p = x j := by
  let u : ℝ := 1 / (2 * (n + 1 : ℝ))
  let p := (1 - ∑ j, x j) / (n + 1 : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have bound : ∑ j, x j ≤ n * u := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => show x j ≤ u from (abs_le.mp (small j)).2)
  have eq : 2 * (n + 1 : ℝ) * u = 1 := by unfold u; field_simp
  have hp : u ≤ p := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < n + 1)).mpr
    nlinarith
  refine ⟨p, fun j => x j + p, hu.le.trans hp, ?_, ?_, fun j => by ring⟩
  · intro j
    have h : -u ≤ x j := (abs_le.mp (small j)).1
    linarith
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    unfold p
    field_simp
    ring

/-- If every nonzero linear functional takes both signs on the decoder
vectors, their affine span requires at least n+1 states. -/
theorem stateFloor {n w : ℕ} (v : Fin (w+1) → Fin n → ℝ)
    (spread : ∀ a : Fin n → ℝ, (∃ j, a j ≠ 0) →
      ∃ s t, (∑ j, a j * v s j) < ∑ j, a j * v t j) :
    n + 1 ≤ w + 1 := by
  let b : Fin n → Fin w → ℝ := fun j s => v s.castSucc j - v (Fin.last w) j
  have li : LinearIndependent ℝ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro a h j
    by_contra hj
    obtain ⟨s,t,lt⟩ := spread a ⟨j,hj⟩
    have same (k : Fin (w+1)) :
        (∑ i, a i * v k i) = ∑ i, a i * v (Fin.last w) i := by
      cases k using Fin.lastCases with
      | last => rfl
      | cast k =>
        have eq := congrFun h k
        simpa [Finset.sum_apply, b, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using eq
    exact lt.ne ((same s).trans (same t).symm)
  have bound := li.fintype_card_le_finrank
  simp only [Module.finrank_pi, Fintype.card_fin] at bound
  omega

end DeepThought.PrivatePhase
