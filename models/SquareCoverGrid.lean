import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace DeepThought.SquareCoverGrid

/-- Differences normalized by a²/m for cosine and a/m for sine and score. -/
theorem range_bound {c s f : ℝ} (cosine : 2*c ≥ 1)
    (sine : 20*s ≥ 1.6*c) (score : 24*f ≥ s) : 600*f ≥ 1 := by
  linarith

theorem crossing {d m a w r : ℝ} (hm : 0 < m)
    (hd : 2*m ≤ d) (width : w*d = 2*a) (hw : 0 < w)
    (gap : 600*r*m ≥ a) : 1/600 ≤ r/w := by
  apply (le_div_iff₀ hw).mpr
  apply le_of_mul_le_mul_right _ hm
  linarith [mul_le_mul_of_nonneg_left hd hw.le]

/-- M k is the mass still undetected after k channels. A bound on the
newly detected mass suffices, including when surviving mass is zero. -/
theorem survivors (M : ℕ → ℝ) (N : ℕ) (start : M 0 = 1)
    (fresh : ∀ k < N, M k / 600 ≤ M k - M (k+1)) :
    M N ≤ (599/600 : ℝ)^N := by
  induction N with
  | zero => simp [start]
  | succ n ih =>
    have prev := ih (fun k hk => fresh k (Nat.lt_succ_of_lt hk))
    rw [pow_succ]
    linarith [fresh n (Nat.lt_succ_self n)]

/-- A marginal bound and factorization along the all-miss prefix suffice. -/
theorem factorized (M p : ℕ → ℝ) (m : ℕ) (start : M 0 = 1)
    (mass : ∀ k, 0 ≤ M k)
    (detect : ∀ k < m^2, 1/600 ≤ p k)
    (factor : ∀ k < m^2, M (k+1) = M k * (1-p k)) :
    M (m^2) ≤ (599/600 : ℝ)^(m^2) := by
  apply survivors M (m^2) start
  intro k hk
  rw [factor k hk]
  linarith [mul_le_mul_of_nonneg_left (detect k hk) (mass k)]

end DeepThought.SquareCoverGrid
