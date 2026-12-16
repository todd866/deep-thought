import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar part of the scattering update contracts by 3/5 per step.
The accumulated effect of bounded incoming amplitudes is at most twice
the bound. A constant input approaches that factor from zero. -/

namespace DeepThought.ScatterLimit
open Filter Topology

/-- A tail bound controls each later sample without a summability assumption. -/
theorem bound (x u : ℕ → ℝ)
    (step : ∀ n, x (n+1) = (3/5 : ℝ) * x n + (4/5 : ℝ) * u n)
    (N : ℕ) (δ : ℝ) (hu : ∀ k ≥ N, |u k| ≤ δ) (t : ℕ) :
    |x (N+t)| ≤ (3/5 : ℝ)^t * |x N| + 2*δ*(1-(3/5 : ℝ)^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, step, pow_succ]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3/5),
      abs_of_pos (by positivity : (0 : ℝ) < 4/5)]
    linarith [hu (N+t) (by omega)]

private theorem decay : Tendsto (fun n : ℕ => (3/5 : ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- Vanishing input suffices even when no uniform decay rate is given. -/
theorem relax (x u : ℕ → ℝ)
    (step : ∀ n, x (n+1) = (3/5 : ℝ) * x n + (4/5 : ℝ) * u n)
    (small : Tendsto u atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp small (ε/4) (by linarith)
  have hu : ∀ k ≥ N, |u k| ≤ ε/4 := by
    intro k hk
    simpa only [Real.dist_eq, sub_zero] using (hN k hk).le
  have hp := decay.mul_const |x N|
  rw [zero_mul] at hp
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hp.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N+K, fun n hn => ?_⟩
  let t := n - N
  have ht : K ≤ t := by unfold t; omega
  rw [Real.dist_eq, sub_zero, show n = N + t by unfold t; omega]
  apply lt_of_le_of_lt (bound x u step N (ε/4) hu t)
  linarith [hK t ht, mul_nonneg he.le (show 0 ≤ (3/5 : ℝ)^t by positivity)]

/-- Two consecutive states recover the incoming amplitude. If the state
converges to zero, the input must converge to zero as well. -/
theorem relax_iff (x u : ℕ → ℝ)
    (step : ∀ n, x (n+1) = (3/5 : ℝ) * x n + (4/5 : ℝ) * u n) :
    Tendsto x atTop (𝓝 0) ↔ Tendsto u atTop (𝓝 0) := by
  refine ⟨?_, relax x u step⟩
  intro hx
  have eq : u = fun n => (5/4 : ℝ) * (x (n+1) - (3/5 : ℝ) * x n) := by
    funext n
    rw [step]
    ring
  rw [eq]
  have ht := (tendsto_add_atTop_iff_nat 1).mpr hx
  simpa using (ht.sub (hx.const_mul (3/5 : ℝ))).const_mul (5/4 : ℝ)

/-- With constant input the finite bound is attained for every time
when δ is nonnegative. The signed response formula also holds for δ < 0. -/
theorem sharp (δ : ℝ) :
    ∃ x : ℕ → ℝ, x 0 = 0 ∧ (∀ n, x (n+1) = (3/5 : ℝ) * x n + (4/5 : ℝ) * δ) ∧
      (∀ n, x n = 2*δ*(1-(3/5 : ℝ)^n)) ∧ Tendsto x atTop (𝓝 (2*δ)) := by
  refine ⟨fun n => 2*δ*(1-(3/5 : ℝ)^n), by simp, ?_, fun _ => rfl, ?_⟩
  · intro n
    dsimp only
    rw [pow_succ]
    ring
  · simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub decay).const_mul (2*δ)

end DeepThought.ScatterLimit
