import ScatterPairs

/-! The whole fibre of the paired sensor is a countable product of
circles. Use the initial readings of the dial experiment without
changing the dynamics, the visible time series or the total budget. -/
namespace DeepThought.ScatterTorus
open ScatterGate ScatterLine ScatterCube ScatterSplit ScatterPairs
open ScatterTolerance (μ)
noncomputable section

def paired (p : Cube) : Set (State Bool) :=
  {s | s ∈ ScatterLevel.level (seed p) (178/3) ∧ ∀ n, loadAt s n = (1/4 : ℝ)^n}

def realise (p : Cube) (z : Torus) := put (seed p) (spin p z)

theorem compatible (p : Cube) (z : Torus) : realise p z ∈ paired p := by
  have h := spin_mem p z
  have he := balance (budget p).1 (p := spin p z) h.1 h.2.1
  have hb := decomposition (budget p).1
  have hz : (extract (seed p)).2 = 0 := by funext n; simp [extract, seed, means, avg]
  rw [hz, ScatterShell.mass_zero, add_zero, (budget p).2] at hb
  have hs : Same (realise p z) (seed p) := ScatterSplit.visible _ _
  refine ⟨⟨hs, he.1, ?_⟩, fun n => ?_⟩
  · unfold realise
    rw [he.2, h.2.2]
    exact hb.symm
  · apply sub_eq_zero.mp
    rw [offset hs, realise, readback, radius, sub_self, mul_zero]

theorem continuous_realise (p : Cube) : Continuous (realise p) :=
  (continuous_put _).comp (continuous_spin p)

theorem realise_mode (p : Cube) (z : Torus) (n : ℕ) :
    mode (extract (realise p z)) n = (μ p n : ℂ) * (z n : ℂ) := by
  rw [realise, readback, spin_mode]

theorem pos (p : Cube) (n : ℕ) : 0 < μ p n := ScatterJoint.positive p n

theorem nonzero (p : Cube) (n : ℕ) : (μ p n : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (pos p n).ne'

theorem injective (p : Cube) : Function.Injective (realise p) := by
  intro z w h
  funext n
  apply Circle.ext
  apply mul_left_cancel₀ (nonzero p n)
  rw [← realise_mode, ← realise_mode, h]

theorem full (p : Cube) : Set.range (realise p) = paired p := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr (compatible p)) ?_
  intro s hs
  have h := hs.1.1
  let a := extract s
  have hn (n : ℕ) : ‖mode a n‖ = μ p n := by
    have e := offset h n
    rw [hs.2 n, sub_self] at e
    change 0 = 2 * (‖mode a n‖^2 - (μ p n)^2) at e
    nlinarith [pos p n, norm_nonneg (mode a n)]
  let z : Torus := fun n => ⟨mode a n / (μ p n : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pos p n),
      div_self (pos p n).ne'])⟩
  have eq (n : ℕ) : mode (spin p z) n = mode a n := by
    rw [spin_mode]
    exact mul_div_cancel₀ _ (nonzero p n)
  have ha : spin p z = a := by
    apply Prod.ext <;> funext n
    · rw [← mode_re, eq, mode_re]
    · rw [← mode_im, eq, mode_im]
  exact ⟨z, (congrArg (put (seed p)) ha).trans (recover h)⟩

def classify (p : Cube) : Torus ≃ₜ ↥(paired p) :=
  ((continuous_realise p).isClosedEmbedding (injective p)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (full p))

end
end DeepThought.ScatterTorus
