import ObserverTicks

namespace DeepThought.ObserverAlias
open Real

-- Both candidate phases have a large enough carrier.
theorem carrier (u v : ℝ) (pos : 0 < u) (small : u ≤ 1/16)
    (lo : 0 ≤ v) (hi : v ≤ 3*u) :
    1 < cos v * (1+u) := by
  have a : v^2 ≤ 9*u^2 := by nlinarith
  have b : 1-u/2 ≤ cos v := by nlinarith [one_sub_sq_div_two_le_cos (x := v)]
  nlinarith

-- The lower harmonic is displaced by z or 3z, with common sign.
theorem both (u z : ℝ) (pos : 0 < u) (lo : 2*u ≤ z) (hi : z ≤ π/4) :
    u ≤ sin z ∧ u ≤ sin (3*z) := by
  have h (x : ℝ) (p : 2*u ≤ x) (q : x ≤ π/2) : u ≤ sin x := by
    have l := mul_le_sin (by linarith : 0 ≤ x) q
    have e : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
    nlinarith
  constructor
  · exact h z lo (by linarith [pi_pos])
  · by_cases q : 3*z ≤ π/2
    · exact h (3*z) (by linarith) q
    · rw [← sin_pi_sub (3*z)]
      exact h _ (by linarith) (by linarith)

theorem collision (u l r s : ℝ) (pos : 0 < u) (small : u ≤ 1/16)
    (left : u ≤ l) (right : u ≤ r) (sign : s = 1 ∨ s = -1) :
    1 < |cos u * (1+s*l)| ∨ 1 < |cos (3*u) * (-1+s*r)| := by
  rcases sign with h|h
  · left
    rw [h, one_mul]
    apply lt_of_lt_of_le _ (le_abs_self _)
    have c : 0 ≤ cos u := by nlinarith [one_sub_sq_div_two_le_cos (x := u)]
    nlinarith [carrier u u pos small pos.le (by linarith)]
  · right
    rw [h, show -1 + -1*r = -(1+r) by ring, mul_neg, abs_neg]
    apply lt_of_lt_of_le _ (le_abs_self _)
    have c : 0 ≤ cos (3*u) := by nlinarith [one_sub_sq_div_two_le_cos (x := 3*u)]
    nlinarith [carrier u (3*u) pos small (by linarith) le_rfl]

end DeepThought.ObserverAlias
