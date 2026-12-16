import PhasePlateau

/-! A persistent sub-quarter-turn closure bound has a discrete set of limits. -/
namespace DeepThought.PhaseThreshold
open PhaseDrift PhasePlateau Filter Topology
noncomputable section
variable {x : ℕ → ℝ} {k : ℕ} {B : ℝ}

theorem only_zero (h : ∀ i, ∃ z : ℤ, PhaseDrift.residual k x i = z)
    (bound : ∀ i, |x i| ≤ B) (narrow : 4*B < 1) (hk : 1 < k)
    (tol : ((k:ℝ)-1)*B < 1) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨z,hz⟩ := branch h bound narrow
  have lim := plateau hz bound hk
  have small : |(z:ℝ)/(1-(k:ℝ))| ≤ B :=
    le_of_tendsto lim.abs (Eventually.of_forall bound)
  have kk : (1:ℝ) < k := by exact_mod_cast hk
  rw [abs_div,abs_of_neg (sub_neg.mpr kk),div_le_iff₀ (by linarith)] at small
  have lt : |(z:ℝ)| < 1 := by linarith
  have zz : |z| < (1:ℤ) := by exact_mod_cast lt
  rw [abs_lt] at zz
  have e : z = 0 := by omega
  simpa [e] using lim

theorem width_four (h : ∀ i, ∃ z : ℤ, PhaseDrift.residual 4 x i = z)
    (bound : ∀ i, |x i| ≤ B) (narrow : 4*B < 1) : Tendsto x atTop (𝓝 0) := by
  apply only_zero h bound narrow (by decide)
  norm_num
  linarith

end
end DeepThought.PhaseThreshold
