import ObserverNoiseChoice

noncomputable section
namespace DeepThought.ObserverHorizon

-- Unnormalized Bayes error when level 3 leads on every all-fire history.
def loss : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => a+b
  | n+1, a, b => loss n (2/3*a) (5/6*b) + min (a/3*(3/4)^n) (b/6)

theorem prefer (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    loss (n+1) a b ≤ loss n (3/4*a) b := by
  induction n generalizing a b with
  | zero =>
    simp only [loss, pow_zero, mul_one]
    linarith [min_le_right (a/3) (b/6)]
  | succ n ih =>
    have h := ih (2/3*a) (5/6*b) (by positivity)
    rw [loss, pow_succ]
    conv_rhs => rw [loss]
    rw [show 2/3*(3/4*a) = 3/4*(2/3*a) by ring,
        show a/3*((3/4)^(n:ℕ)*(3/4)) = 3/4*a/3*(3/4)^n by ring]
    exact add_le_add h le_rfl

theorem decay (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    loss n a b ≤ b*(5/6)^n + a*(4*(3/4)^n - 3*(2/3)^n) := by
  induction n generalizing a b with
  | zero => simp [loss]; linarith
  | succ n ih =>
    rw [loss, pow_succ, pow_succ, pow_succ]
    linarith [ih (2/3*a) (5/6*b) (by positivity),
      min_le_left (a/3*(3/4)^n) (b/6)]

end DeepThought.ObserverHorizon
