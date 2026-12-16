import CommitBit

/-! A chord with one endpoint on the horizontal axis attains the
largest ambiguity of the real coordinate plus a hemisphere bit. -/
namespace DeepThought.CommitMinimax
open CommitBit CommitArc
noncomputable section

theorem ambiguous {r ε : ℝ} (hr : 0 ≤ r) (he : 0 ≤ ε) :
    ∃ a b : ℂ, ∃ t : ℝ, ‖a‖ = r ∧ ‖b‖ = r ∧ bit a = bit b ∧
      |t-a.re| ≤ ε ∧ |t-b.re| ≤ ε ∧ ‖a-b‖ = 2 * error r ε := by
  let q := min ε r
  let x := r-2*q
  let a : ℂ := ⟨r, 0⟩
  let b : ℂ := ⟨x, height r x⟩
  have hq : 0 ≤ q := le_min he hr
  have eq : q ≤ ε := min_le_left _ _
  have h := on_arc (abs_le.mpr (show -r ≤ x ∧ x ≤ r by
    unfold x
    constructor <;> linarith [show q ≤ r from min_le_right _ _]))
  refine ⟨a, b, r-q, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ‖(r : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  · have hs : ‖b‖^2 = r^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← pow_two, ← pow_two]
      exact h
    nlinarith [norm_nonneg b]
  · simp [a, b, bit, height, Real.sqrt_nonneg]
  · change |r-q-r| ≤ ε
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · change |r-q-(r-2*q)| ≤ ε
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hs : ‖a-b‖^2 = (2 * error r ε)^2 := by
      rw [distance, mul_pow, error, Real.sq_sqrt (mul_nonneg hr hq)]
      change (r-x)^2 + (0-height r x)^2 = 2^2 * (r*q)
      dsimp [x] at *
      linarith
    have hp : 0 ≤ error r ε := Real.sqrt_nonneg _
    nlinarith [norm_nonneg (a-b)]

theorem sharp {r ε : ℝ} (hr : 0 ≤ r) (he : 0 ≤ ε) (w : ℝ) :
    (∃ g, Guarantees r ε w g) ↔ error r ε ≤ w := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a,b,t,ha,hb,same,ea,eb,dist⟩ := ambiguous hr he
    have tri := dist_triangle a (g t (bit a)) b
    simp only [dist_eq_norm] at tri
    rw [norm_sub_rev a (g t (bit a)), dist] at tri
    have bnd := hg b hb t eb
    rw [← same] at bnd
    linarith [hg a ha t ea]
  · exact fun h => ⟨decode r ε, fun z hz t ht => (upper hr he z hz t ht).trans h⟩

end
end DeepThought.CommitMinimax
