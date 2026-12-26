import Mathlib
namespace DeepThought.FaultClock
open Filter Topology Finset
noncomputable section

-- A persistent edge propagates vanishing occupancy backwards.
theorem back (x y : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (pos : ∀ t, 0 ≤ x t) (step : ∀ t, c*x t ≤ y (t+1))
    (hy : Tendsto y atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  have ht : Tendsto (fun t => y (t+1)/c) atTop (𝓝 0) := by
    simpa using (hy.comp (tendsto_add_atTop_nat 1)).div_const c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht pos
    (fun t => (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact step t))

variable {S : Type} [Fintype S]

-- Some state retains nonvanishing occupancy in any finite probability vector.
theorem persists (p : ℕ → S → ℝ) (mass : ∀ t, ∑ s, p t s = 1) :
    ∃ s, ¬ Tendsto (fun t => p t s) atTop (𝓝 0) := by
  by_contra! h
  have lim : Tendsto (fun t => ∑ s, p t s) atTop (𝓝 (∑ _s : S, (0:ℝ))) :=
    tendsto_finsetSum _ (fun s _ => h s)
  simp only [mass, sum_const_zero] at lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds lim)

-- A single closed communicating class, common to both experiments.
theorem conflict (p q : ℕ → S → ℝ) (out : S → Bool)
    (mp : ∀ t, ∑ s, p t s = 1) (mq : ∀ t, ∑ s, q t s = 1)
    (reach : ∀ x y, ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ t, c*p t x ≤ p (t+k) y)
    (pos : ∀ t x, 0 ≤ p t x)
    (hp : ∀ x, out x = true → Tendsto (fun t => p t x) atTop (𝓝 0))
    (hq : ∀ x, out x = false → Tendsto (fun t => q t x) atTop (𝓝 0)) :
    False := by
  obtain ⟨x, hx⟩ := persists p mp
  obtain ⟨y, hy⟩ := persists q mq
  have h : out y = true := by
    cases e : out y with
    | false => exact False.elim (hy (hq y e))
    | true => rfl
  obtain ⟨k,c,hc,hstep⟩ := reach x y
  have ht : Tendsto (fun t => p (t+k) y/c) atTop (𝓝 0) := by
    simpa using ((hp y h).comp (tendsto_add_atTop_nat k)).div_const c
  exact hx (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun t => pos t x) (fun t => (le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hstep t)))

theorem hitBound (M : ℕ) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (1-p)^M ≤ 1/(1+M*p) := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    refine le_trans (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu)) ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg p)]

end
end DeepThought.FaultClock
