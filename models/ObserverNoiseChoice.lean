import ObserverDither

noncomputable section
namespace DeepThought.ObserverNoiseChoice
open ObserverDither

-- Conditional silence probabilities after a firing and after a silence.
def simulate (u v q : ℝ) := (1-q)*u + q*v

theorem twoLevels (r : ℝ) :
    ∃ u v : ℝ, u ∈ Set.Icc (0:ℝ) 1 ∧ v ∈ Set.Icc (0:ℝ) 1 ∧
      simulate u v (quiet 1 3) = quiet 1 r ∧ simulate u v (quiet 3 3) = quiet 3 r := by
  rcases le_or_gt r 1 with h | h
  · exact ⟨0, 0, by norm_num, by norm_num, by simp [simulate, quiet, h],
      by simp [simulate, quiet, show r ≤ 3 by linarith]⟩
  have hp : 0 < r := by linarith
  rcases le_or_gt r 3 with k | k
  · refine ⟨0, 3*((r-1)/(2*r)), by norm_num, ?_, ?_, ?_⟩
    · constructor <;> field_simp <;> linarith
    · norm_num [simulate, quiet, not_le.mpr h]; ring
    · norm_num [simulate, quiet, k]
  · refine ⟨(r-3)/(2*r), (r+3)/(2*r), ?_, ?_, ?_, ?_⟩
    · constructor <;> field_simp <;> linarith
    · constructor <;> field_simp <;> linarith
    · norm_num [simulate, quiet, not_le.mpr h]; field_simp; ring
    · norm_num [simulate, quiet, not_le.mpr k]

theorem noUniversal : ¬ ∃ r : ℝ, ∀ s : ℝ, ∃ u v : ℝ,
    ∀ x : ℝ, x = 1 ∨ x = 2 ∨ x = 3 → simulate u v (quiet x r) = quiet x s := by
  rintro ⟨r, hr⟩
  rcases le_or_gt r 2 with h | h
  · obtain ⟨u,v,H⟩ := hr 3
    have a := H 2 (by simp)
    have b := H 3 (by simp)
    norm_num [quiet, h, show r ≤ 3 by linarith] at a b
    linarith
  obtain ⟨u,v,H⟩ := hr 2
  have a := H 1 (by simp)
  have b := H 2 (by simp)
  have c := H 3 (by simp)
  have hp : 0 < r := by linarith
  norm_num [simulate, quiet, not_le.mpr h, show ¬ r ≤ 1 by linarith] at a b c
  split at c <;> field_simp at a b c <;> nlinarith

end DeepThought.ObserverNoiseChoice
