import PhaseMarginalGame
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

noncomputable section
namespace DeepThought.PhaseCycleGame

def base (s : ℕ) : ℕ :=
  if s % 1000 < 755 then 0 else if s % 1000 < 999 then 1 else 4

def padded (k s : ℕ) : ℕ :=
  let i := s % (2376000*k)
  if i < 2375000*k then base i else 5

theorem sameWindow (k h j i s : ℕ) (block : j+h < 2375*k)
    (offset : i < 1000) (tick : s < h) :
    padded k (1000*j+i+s) = base (i+s) := by
  have inside : 1000*j+i+s < 2375000*k := by omega
  unfold padded
  rw [Nat.mod_eq_of_lt (show 1000*j+i+s < 2376000*k by omega)]
  simp only [ite_eq_left inside]
  unfold base
  rw [Nat.add_assoc, Nat.mul_add_mod]

theorem nullScore (k : ℝ) :
    4 * (2375*k*248 + 1000*k*5) = 2376000*k := by linarith

-- p is the probability of declaring by h on the fixed alternative cycle.
theorem ceiling (p : ℝ) (h : ℕ)
    (bound : ∀ k : ℕ, h < k →
      (2375*(k:ℝ)-h)*p ≤ 2376*(k:ℝ)/20) :
    p ≤ 594/11875 := by
  by_contra! bad
  have pos : 0 < 2375*p - 2376/20 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (max (h:ℝ) ((h:ℝ)*p / (2375*p - 2376/20)))
  obtain ⟨large,strict⟩ := max_lt_iff.mp hk
  have hk' : h < k := by exact_mod_cast large
  have gap := (div_lt_iff₀ pos).mp strict
  linarith [bound k hk']

theorem anytime (p : ℕ → ℝ)
    (bound : ∀ h k : ℕ, h < k →
      (2375*(k:ℝ)-h)*p h ≤ 2376*(k:ℝ)/20) :
    (⨆ h, p h) ≤ 594/11875 :=
  ciSup_le fun h => ceiling _ h (bound h)

end DeepThought.PhaseCycleGame
