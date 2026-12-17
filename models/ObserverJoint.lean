import ObserverTarget

namespace DeepThought.ObserverJoint

-- At radius 37/7, the expected count before random rounding is (37+7S)/2.
def count (x : ℝ) (k : ℕ) := |(k:ℝ) - (37+7*x)/2| < 1

theorem admissible (x : ℝ) (lo : 0 ≤ x) (hi : x ≤ 3) (k : ℕ) (h : count x k) :
    18 ≤ k ∧ k ≤ 29 := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  have u : (17:ℝ) < k := by linarith
  have v : (k:ℝ) < 30 := by linarith
  have i : 17 < k := by exact_mod_cast u
  have j : k < 30 := by exact_mod_cast v
  omega

theorem peak (x : ℝ) (ends : x = 1 ∨ x = 3) (k j : ℕ) (h : count x k)
    (damage : j ≤ k+3 ∧ k ≤ j+3) : j ≥ 26 ↔ x = 3 := by
  obtain ⟨a,b⟩ := abs_lt.mp h
  rcases ends with h1 | h3
  · have u : (k:ℝ) < 23 := by linarith
    have i : k < 23 := by exact_mod_cast u
    have g : j < 26 := by omega
    exact iff_of_false (by omega) (by linarith)
  · have u : (28:ℝ) < k := by linarith
    have i : 28 < k := by exact_mod_cast u
    exact iff_of_true (by omega) h3

theorem shortPeak (n r : ℝ) (size : n = 29 ∨ n = 31)
    (lo : 3 ≤ r) (hi : r ≤ n/7) :
    1 ≤ 21*r/n ∧ 21*r/n ≤ 3 ∧ n*((r+21*r/n)/(2*r)) = (n+21)/2 := by
  have pos : 0 < r := by linarith
  rcases size with h | h <;> subst n <;> constructor
  all_goals first | linarith | (constructor <;> first | linarith | field_simp)

end DeepThought.ObserverJoint
