import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Real Set

namespace DeepThought.FarBootstrap

/-- A derivative bounded by `K * exp (-γ s)` keeps `F` below `F 0 + K / γ`. -/
theorem far_le_of_exp_deriv (K γ : ℝ) (hK : 0 ≤ K) (hγ : 0 < γ) (F f : ℝ → ℝ)
    (hder : ∀ s ≥ 0, HasDerivAt F (f s) s ∧ f s ≤ K * Real.exp (-γ * s)) :
    ∀ s ≥ 0, F s ≤ F 0 + K / γ := by
  have hpos : ∀ s, 0 ≤ (K / γ) * Real.exp (-γ * s) :=
    fun s => mul_nonneg (div_nonneg hK hγ.le) (Real.exp_pos _).le
  -- primitive of `K * exp (-γ s)`, here written with its sign flipped
  have hp : ∀ s, HasDerivAt (fun s => -(K / γ) * Real.exp (-γ * s))
      (K * Real.exp (-γ * s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-γ * s)) (Real.exp (-γ * s) * -γ) s := by
      simpa only [id_eq, mul_one] using
        HasDerivAt.exp ((hasDerivAt_id s).const_mul (-γ))
    have h2 := h1.const_mul (-(K / γ))
    rw [show -(K / γ) * (Real.exp (-γ * s) * -γ) = K * Real.exp (-γ * s) from by field_simp] at h2
    exact h2
  have hd := fun s (hs : 0 ≤ s) => (hder s hs).1.sub (hp s)
  have hanti : AntitoneOn (fun s => F s - -(K / γ) * Real.exp (-γ * s)) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have h0 : 0 ≤ s := interior_subset hs
        exact (hd s h0).deriv.le.trans (sub_nonpos.mpr (hder s h0).2))
  intro s hs
  have h := hanti (mem_Ici.2 (le_refl 0)) (mem_Ici.2 hs) hs
  simp only [mul_zero, Real.exp_zero] at h
  linarith [hpos s]

/-- The bootstrap assumptions are inconsistent: the far stretch is bounded, so the near
stretch would have to grow faster than `a * s` with `a < 1/4`. -/
theorem far_bootstrap_inconsistent (N F f : ℝ → ℝ) (a b d D C : ℝ)
    (hD : 0 ≤ D) (ha : a < 1 / 4) (hab : a + b < 2 / 5)
    (hNF : ∀ s ≥ 0, s / 4 - C ≤ N s + F s) (hN : ∀ s ≥ 0, N s ≤ a * s + d)
    (hF : ∀ s ≥ 0, F s ≤ b * s)
    (hder : ∀ s ≥ 0, HasDerivAt F (f s) s ∧ f s ≤ D * Real.exp (N s + F s - 2 / 5 * s)) :
    False := by
  have hγ : 0 < 2 / 5 - a - b := by linarith
  have hK : 0 ≤ D * Real.exp d := by positivity
  -- `γ = 2/5 - a - b`, `K = D * exp d`: the derivative bound collapses to `K * exp (-γ s)`
  have hb : ∀ s ≥ 0, f s ≤ D * Real.exp d * Real.exp (-(2 / 5 - a - b) * s) := by
    intro s hs
    have h1 : N s + F s - 2 / 5 * s ≤ d - (2 / 5 - a - b) * s := by
      have e : a * s + d + b * s - 2 / 5 * s = d - (2 / 5 - a - b) * s := by ring
      linarith [hN s hs, hF s hs]
    calc f s ≤ D * Real.exp (N s + F s - 2 / 5 * s) := (hder s hs).2
      _ ≤ D * Real.exp (d - (2 / 5 - a - b) * s) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hD
      _ = D * Real.exp d * Real.exp (-(2 / 5 - a - b) * s) := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, sub_eq_add_neg]
  have hFs := far_le_of_exp_deriv (D * Real.exp d) (2 / 5 - a - b) hK hγ F f
    (fun s hs => ⟨(hder s hs).1, hb s hs⟩)
  -- `F` is bounded, so the lower bound on `N + F` forces `s * (1/4 - a)` to be bounded
  have key : ∀ s ≥ 0,
      s * (1 / 4 - a) ≤ d + F 0 + D * Real.exp d / (2 / 5 - a - b) + C := by
    intro s hs
    linarith [hNF s hs, hN s hs, hFs s hs]
  let M := d + F 0 + D * Real.exp d / (2 / 5 - a - b) + C
  let s := max 0 (M / (1/4-a) + 1)
  have h : M / (1/4-a) < s := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  exact (not_lt_of_ge (key s (le_max_left _ _))) ((div_lt_iff₀ (by linarith : 0 < 1/4-a)).mp h)

/-- No line of slope below one quarter can cap all late near integrals.
The explicit bound on the initial segment avoids any continuity premise on N. -/
theorem late_exceedance (N F f : ℝ → ℝ) (a b D C start : ℝ)
    (hD : 0 ≤ D) (ha : a < 1 / 4) (hb : b ≤ 3 / 20)
    (hNF : ∀ s ≥ 0, s / 4 - C ≤ N s + F s)
    (hF : ∀ s ≥ 0, F s ≤ b * s)
    (hder : ∀ s ≥ 0, HasDerivAt F (f s) s ∧ f s ≤ D * Real.exp (N s + F s - 2 / 5 * s))
    (early : ∃ d, ∀ s ≥ 0, s ≤ start → N s ≤ a*s+d) :
    ∃ s > start, 0 ≤ s ∧ a*s < N s := by
  obtain ⟨d, hd⟩ := early
  by_contra no
  apply far_bootstrap_inconsistent N F f a b (max d 0) D C hD ha (by linarith) hNF _ hF hder
  intro s hs
  by_cases he : s ≤ start
  · exact (hd s hs he).trans (add_le_add_right (le_max_left _ _) _)
  · have h : N s ≤ a*s := le_of_not_gt (fun h => no ⟨s, lt_of_not_ge he, hs, h⟩)
    exact h.trans (le_add_of_nonneg_right (le_max_right _ _))

end DeepThought.FarBootstrap
