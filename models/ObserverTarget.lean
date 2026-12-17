import ObserverRadius
import Mathlib.Tactic.FieldSimp

namespace DeepThought.ObserverTarget

def Rounded (r x : ℝ) (k : ℕ) : Prop :=
  |(k:ℝ) - 29*((r+x)/(2*r))| < 1

theorem hidden (x : ℝ) (lo : 1 ≤ x) (hi : x ≤ 3) (k : ℕ)
    (obs : Rounded (87/13) x k) : 16 ≤ k ∧ k ≤ 21 := by
  unfold Rounded at obs
  obtain ⟨h,g⟩ := abs_lt.mp obs
  field_simp at h g
  have a : (15:ℝ) < k := by linarith
  have b : (k:ℝ) < 22 := by linarith
  have c : 15 < k := by exact_mod_cast a
  have d : k < 22 := by exact_mod_cast b
  omega

theorem nestedCost (j k : ℕ) (lo : 16 ≤ k) (hi : k ≤ 21) :
    (j < k ∧ ¬ j < 18) ∨ (j < 18 ∧ ¬ j < k) → 16 ≤ j ∧ j < 21 := by omega

theorem erase (k : ℕ) (lo : 16 ≤ k) (hi : k ≤ 21) :
    k - 18 + (18 - k) ≤ 3 := by omega

theorem endpoint (k : ℕ) :
    (Rounded (29/7) 1 k → k = 18) ∧ (Rounded (29/7) 3 k → k = 25) := by
  unfold Rounded
  constructor <;> intro h <;> rw [abs_lt] at h
  · have a : (17:ℝ) < k := by linarith
    have b : (k:ℝ) < 19 := by linarith
    have c : 17 < k := by exact_mod_cast a
    have d : k < 19 := by exact_mod_cast b
    omega
  · have a : (24:ℝ) < k := by linarith
    have b : (k:ℝ) < 26 := by linarith
    have c : 24 < k := by exact_mod_cast a
    have d : k < 26 := by exact_mod_cast b
    omega

theorem classify (k received : ℕ) (possible : k = 18 ∨ k = 25)
    (damage : received ≤ k+3 ∧ k ≤ received+3) :
    received ≥ 22 ↔ k = 25 := by omega

theorem radiusLimit (r : ℝ) (positive : 0 < r) (needed : 7 ≤ 29/r) :
    r ≤ 29/7 := by
  have := (le_div_iff₀ positive).mp needed
  linarith

end DeepThought.ObserverTarget
