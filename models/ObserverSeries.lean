import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

noncomputable section
namespace DeepThought.ObserverSeries
open Real

def wave (t : ℝ) (n : ℕ) : ℝ :=
  (1/2:ℝ)^(n+1) * sin (√(↑n+1)*t)
def phase (v t : ℝ) := v*t + (∑' n, wave t n)/16

theorem major {f g : ℕ → ℝ} {C : ℝ} (hg : HasSum g C) (h : ∀ n, ‖f n‖ ≤ g n) :
    Summable f ∧ |∑' n, f n| ≤ C := by
  have hf := hg.summable.of_norm_bounded h
  have hn : Summable (fun n => ‖f n‖) := hg.summable.of_norm_bounded (by
    intro n
    rw [norm_norm]
    exact h n)
  refine ⟨hf, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hn).trans
    ((hn.tsum_le_tsum h hg.summable).trans_eq hg.tsum_eq)

theorem geom : HasSum (fun n : ℕ => (1/2:ℝ)^n) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num

theorem tail (t : ℝ) (N : ℕ) :
    Summable (fun n => wave t (n+N)) ∧
    |∑' n, wave t (n+N)| ≤ (1/2:ℝ)^N := by
  have hs := geom.mul_right ((1/2:ℝ)^(N+1))
  rw [pow_succ, show 2*((1/2:ℝ)^N*(1/2)) = (1/2:ℝ)^N by ring] at hs
  apply major hs
  intro n
  simp only [wave, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ (1/2:ℝ)^(n+N+1) by positivity)]
  rw [Nat.add_assoc, pow_add, pow_succ _ N]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

def partialPhase (v t : ℝ) (N : ℕ) := v*t + (∑ n ∈ Finset.range N, wave t n)/16

theorem truncation (v t : ℝ) (N : ℕ) :
    |phase v t - partialPhase v t N| ≤ (1/2:ℝ)^N/16 := by
  have ht : Summable (wave t) := by simpa using (tail t 0).1
  unfold phase partialPhase
  rw [← Summable.sum_add_tsum_nat_add N ht, add_sub_add_left_eq_sub, ← sub_div,
    add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 16)]
  exact div_le_div_of_nonneg_right (tail t N).2 (by norm_num)

-- Reverse every oscillator beyond N. At each time the partial sum is
-- a common pre-wrap reading for either world with the stated error budget.
def reversedTail (v t : ℝ) (N : ℕ) := 2 * partialPhase v t N - phase v t

theorem commonRecord (v : ℝ) (N : ℕ) (e : ℝ) (enough : (1/2:ℝ)^N/16 ≤ e) :
    ∀ t : ℝ, |phase v t - partialPhase v t N| ≤ e ∧
      |reversedTail v t N - partialPhase v t N| ≤ e := by
  intro t
  have h := (truncation v t N).trans enough
  refine ⟨h, ?_⟩
  unfold reversedTail
  rw [show 2 * partialPhase v t N - phase v t - partialPhase v t N =
    -(phase v t - partialPhase v t N) by ring, abs_neg]
  exact h

theorem origin (v : ℝ) : phase v 0 = 0 := by simp [phase, wave]

theorem envelope (v t : ℝ) : |phase v t - v*t| ≤ 1/16 := by
  simp only [phase, add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 16)]
  exact div_le_div_of_nonneg_right (by simpa using (tail t 0).2) (by norm_num)

theorem mass : HasSum (fun n : ℕ => (1/2:ℝ)^(n+1)*((n:ℝ)+1)) 2 := by
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/2:ℝ)) (by norm_num)
  convert (hs.add geom).mul_right (1/2:ℝ) using 1
  · funext n
    simp only [pow_succ]
    ring
  · norm_num

theorem speed (v t s : ℝ) (hv : |v| ≤ 7/8) :
    |phase v t - phase v s| ≤ |t-s| := by
  have h := major (f := fun n => wave t n - wave s n) (mass.mul_right |t-s|) (by
    intro n
    simp only [wave, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ (1/2:ℝ)^(n+1) by positivity)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (sqrt_le_self_iff.mpr (Or.inr (by simp))) (abs_nonneg _))
  have ht : Summable (wave t) := by simpa using (tail t 0).1
  have hs : Summable (wave s) := by simpa using (tail s 0).1
  unfold phase
  rw [add_sub_add_comm, ← mul_sub, ← sub_div, ← ht.tsum_sub hs]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 16)]
  linarith [h.2, mul_le_mul_of_nonneg_right hv (abs_nonneg (t-s))]

end DeepThought.ObserverSeries
