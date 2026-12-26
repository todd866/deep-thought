import Mathlib

namespace DeepThought.NoisyRun
noncomputable section

-- Pass probability depends on the entire preceding transcript, newest first.
abbrev Policy := List Bool → ℝ

def score (p : Policy) (g : ℕ → ℝ) : ℕ → List Bool → ℕ → ℝ
  | 0, _, k => g k
  | n+1, h, k =>
    (1 - p h) * score p g n (false :: h) k +
    p h * score p g n (true :: h) (k+1)

def coin (a : ℝ) (_ : List Bool) := a

theorem coinForget (a : ℝ) (g : ℕ → ℝ) (n : ℕ) (h : List Bool) (k : ℕ) :
    score (coin a) g n h k = score (coin a) g n [] k := by
  induction n generalizing h k with
  | zero => rfl
  | succ n ih =>
    rw [score, score]
    simp only [coin, ih]

theorem coinMono (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (g : ℕ → ℝ) (hg : Monotone g) (n : ℕ) (h : List Bool) :
    Monotone (score (coin a) g n h) := by
  induction n generalizing h with
  | zero => exact hg
  | succ n ih =>
    intro i j hij
    rw [score, score]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ hij) (sub_nonneg.mpr hb))
      (mul_le_mul_of_nonneg_left (ih _ (Nat.add_le_add_right hij 1)) ha)

theorem compareScore (p q : Policy) (hp : ∀ h, 0 ≤ p h ∧ p h ≤ 1)
    (hq : ∀ h, 0 ≤ q h ∧ q h ≤ 1) (hpq : ∀ h, p h ≤ q h)
    (g : ℕ → ℝ) (ordered : ∀ n h k,
      score p g n (false :: h) k ≤ score p g n (true :: h) (k+1) ∨
      score q g n (false :: h) k ≤ score q g n (true :: h) (k+1))
    (n : ℕ) (h : List Bool) (k : ℕ) :
    score p g n h k ≤ score q g n h k := by
  induction n generalizing h k with
  | zero => exact le_rfl
  | succ n ih =>
    rw [score, score]
    have step (x y : ℝ) (hxy : x ≤ y) :
        (1-p h)*x + p h*y ≤ (1-q h)*x + q h*y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (hpq h)) (sub_nonneg.mpr hxy)]
    have lift (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) :=
      add_le_add (mul_le_mul_of_nonneg_left (ih (false::h) k) (sub_nonneg.mpr ha.2))
        (mul_le_mul_of_nonneg_left (ih (true::h) (k+1)) ha.1)
    rcases ordered n h k with e | e
    · exact (step _ _ e).trans (lift _ (hq h))
    · exact (lift _ (hp h)).trans (step _ _ e)

theorem coinOrdered (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1)
    (g : ℕ → ℝ) (hg : Monotone g) (n : ℕ) (h : List Bool) (k : ℕ) :
    score (coin a) g n (false::h) k ≤ score (coin a) g n (true::h) (k+1) := by
  rw [coinForget a g n (false::h), coinForget a g n (true::h)]
  exact coinMono a ha.1 ha.2 g hg n [] (Nat.le_succ k)

theorem testGap (p q : Policy) (hp : ∀ h, 0 ≤ p h ∧ p h ≤ 1)
    (hq : ∀ h, 0 ≤ q h ∧ q h ≤ 1)
    (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (low : ∀ h, a ≤ p h) (high : ∀ h, q h ≤ b)
    (g : ℕ → ℝ) (hg : Monotone g) (n : ℕ) :
    score (coin a) g n [] 0 - score (coin b) g n [] 0 ≤
    score p g n [] 0 - score q g n [] 0 :=
  sub_le_sub
    (compareScore (coin a) p (fun _ => ha) hp low g
      (fun i h k => Or.inl (coinOrdered a ha g hg i h k)) n [] 0)
    (compareScore q (coin b) hq (fun _ => hb) high g
      (fun i h k => Or.inr (coinOrdered b hb g hg i h k)) n [] 0)

end
end DeepThought.NoisyRun
