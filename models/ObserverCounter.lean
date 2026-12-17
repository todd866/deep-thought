import ObserverHorizon

noncomputable section
namespace DeepThought.ObserverCounter
open ObserverHorizon

-- The three states are zero, one and at least two silences.
-- Entries are probabilities under level 1 of zero and exactly one.
def state : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n+1 => (2/3*(state n).1, (state n).1/3 + 3/4*(state n).2)

theorem distribution (n : ℕ) :
    state n = ((2/3)^n, 4*((3/4)^n - (2/3)^n)) := by
  induction n with
  | zero => norm_num [state]
  | succ n ih =>
    rw [state, ih, pow_succ, pow_succ]
    apply Prod.ext <;> simp <;> ring

theorem exactLoss (n : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    (h : 2*a*(4/5)^n ≤ b) :
    loss (n+1) a b = b*(5/6)^(n+1) + a*(4*(3/4)^(n+1) - 3*(2/3)^(n+1)) := by
  induction n generalizing a b with
  | zero =>
    rw [loss, loss, pow_zero, mul_one, min_eq_left (by linarith [show 2*a ≤ b by simpa using h])]
    ring
  | succ n ih =>
    have cmp : 2*a*(3/4)^(n+1) ≤ b :=
      le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ)/4 ≤ 4/5) _) (by positivity)) h
    rw [pow_succ] at h
    rw [loss, min_eq_left (by linarith), ih (2/3*a) (5/6*b) (by positivity) (by linarith)]
    simp only [pow_succ]
    ring

theorem threeStates (n : ℕ) (hn : 5 ≤ n) :
    loss n 1 1 = (5/6)^n + (state n).1 + (state n).2 := by
  cases n with
  | zero => omega
  | succ n =>
    have h : (4/5:ℝ)^n ≤ (4/5:ℝ)^4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [exactLoss n 1 1 (by norm_num) (by linarith), distribution]
    simp
    ring

-- Once level 3 is eliminated, radius 2 dominates. Resolve this branch
-- analytically, retaining both choices on the all-firing path.
def bayes : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, a, b, c => min (a+b) (min (b+c) (a+c))
  | n+1, a, b, c => min (bayes n (3/4*a) b c)
      (bayes n (2/3*a) (5/6*b) c + min (a/3*(3/4)^n) (b/6))

theorem sandwich (n : ℕ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min c (loss n a b) ≤ bayes n a b c ∧ bayes n a b c ≤ loss n a b := by
  induction n generalizing a b with
  | zero =>
    rw [bayes, loss]
    exact ⟨le_min (min_le_right _ _) (le_min
      ((min_le_left _ _).trans (by linarith)) ((min_le_left _ _).trans (by linarith))),
      min_le_left _ _⟩
  | succ n ih =>
    have u := ih (3/4*a) b (by positivity) hb
    have v := ih (2/3*a) (5/6*b) (by positivity) (by positivity)
    rw [bayes]
    constructor
    · apply le_min
      · exact (min_le_min le_rfl (prefer n a b ha)).trans u.1
      · rw [loss]
        have hq : 0 ≤ min (a/3*(3/4)^n) (b/6) := le_min (by positivity) (by positivity)
        apply le_trans _ (add_le_add v.1 (le_refl _))
        rcases le_total c (loss n (2/3*a) (5/6*b)) with h | h
        · rw [min_eq_left h]
          exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right h]
          exact min_le_right _ _
    · rw [loss]
      exact (min_le_right _ _).trans (add_le_add v.2 le_rfl)

theorem optimalCounter (n : ℕ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ratio : 2*a*(4/5)^n ≤ b)
    (small : b*(5/6)^(n+1) + a*(4*(3/4)^(n+1) - 3*(2/3)^(n+1)) ≤ c) :
    bayes (n+1) a b c =
      b*(5/6)^(n+1) + a*((state (n+1)).1 + (state (n+1)).2) := by
  have bounds := sandwich (n+1) a b c ha hb
  rw [exactLoss n a b ha ratio, min_eq_right small] at bounds
  rw [le_antisymm bounds.2 bounds.1, distribution]
  dsimp only
  ring

end DeepThought.ObserverCounter
