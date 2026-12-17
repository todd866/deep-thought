import ObserverRank

namespace DeepThought.ObserverPeriod

-- A unit direction expanded in a basis with inner product ±1/2.
theorem mixture (a b : ℝ)
    (unit : a^2+b^2+a*b = 1 ∨ a^2+b^2-a*b = 1) :
    |a| + |b| ≤ 2 := by
  have h : a^2+b^2 ≤ 2 := by
    rcases unit with q|q <;> nlinarith [sq_nonneg (a+b), sq_nonneg (a-b)]
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a|-|b|)]

-- One strictly cheaper folded term suffices to leave a finite precision budget.
theorem slack (ε tail special noise : ℝ) (mass : tail ≤ ε/3)
    (positive : 0 < special) (quiet : noise ≤ special/2) :
    tail + (2*tail-special) + noise < ε := by linarith

-- A triple of unit sampled directions can cancel only if the first
-- two coefficients have enough mass to balance the last.
theorem triangle (a b c x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (cancel : a*x+b*y+c = 0) (sat : |c| = 1) :
    2 ≤ |a|+|b|+|c| := by
  have q : |a*x+b*y| = 1 := by rw [show a*x+b*y = -c by linarith, abs_neg, sat]
  have h := abs_add_le (a*x) (b*y)
  rw [abs_mul, abs_mul] at h
  linarith [mul_le_of_le_one_right (abs_nonneg a) hx,
    mul_le_of_le_one_right (abs_nonneg b) hy]

theorem reinforce (a b c u v w r : ℝ) (mass : 2 ≤ |a|+|b|+|c|)
    (h : 11/20 ≤ r) (x : 19/20*|a| ≤ a*u) (y : 19/20*|b| ≤ b*v)
    (z : 19/20*|c| ≤ c*w) : 1 < r*(a*u+b*v+c*w) := by
  have q : 19/10 ≤ a*u+b*v+c*w := by linarith
  nlinarith

end DeepThought.ObserverPeriod
