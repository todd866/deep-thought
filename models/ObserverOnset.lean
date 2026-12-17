import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace DeepThought.ObserverOnset
open Filter Topology

variable {I : Type*}
def step (x : I → ℝ) (i : I) := -2 * x i
def back (x : I → ℝ) (i : I) := -x i / 2
def clip (a : ℝ) := max (-1) (min 1 a)
def polarity (a : ℝ) : ℝ := if 0 < a then 1 else if a < 0 then -1 else 0
def readout (w x : I → ℝ) := ∑' i, w i * clip (x i)

theorem reversible (x : I → ℝ) : back (step x) = x ∧ step (back x) = x := by
  constructor <;> funext i <;> simp only [step,back] <;> ring

theorem iterate (n : ℕ) (x : I → ℝ) (i : I) :
    (step^[n] x) i = (-1:ℝ)^n * (2^n*x i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', step, ih, pow_succ, pow_succ]; ring

theorem oddClip (a : ℝ) : clip (-a) = -clip a := by
  unfold clip
  rcases le_total a (-1) with h | h
  · rw [min_eq_left (by linarith : 1 ≤ -a), max_eq_right (by norm_num : (-1:ℝ) ≤ 1),
      min_eq_right (by linarith : a ≤ 1), max_eq_left h]
    norm_num
  rcases le_total a 1 with g | g
  · rw [min_eq_right (by linarith : -a ≤ 1), max_eq_right (by linarith : -1 ≤ -a),
      min_eq_right g, max_eq_right h]
  · rw [min_eq_right (by linarith : -a ≤ 1), max_eq_left (by linarith : -a ≤ -1),
      min_eq_left g, max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]

theorem signed (n : ℕ) (a : ℝ) : clip ((-1:ℝ)^n*a) = (-1:ℝ)^n*clip a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, neg_one_mul, oddClip, ih]; ring

theorem settles (a : ℝ) : ∀ᶠ n : ℕ in atTop, clip (2^n*a) = polarity a := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  rcases lt_trichotomy 0 a with g | g | g
  · filter_upwards [h.eventually (eventually_ge_atTop (1/a))] with n hn
    simp [polarity, g, clip, min_eq_left ((div_le_iff₀ g).mp hn)]
  · subst a; simp [clip, polarity]
  · filter_upwards [h.eventually (eventually_ge_atTop (1/(-a)))] with n hn
    have b : 2^n*a ≤ -1 := by linarith [(div_le_iff₀ (neg_pos.mpr g)).mp hn]
    simp [polarity, g, not_lt.mpr g.le, clip, min_eq_right (by linarith : 2^n*a ≤ 1), max_eq_left b]

theorem collective (w x : I → ℝ) (hw : Summable (fun i => |w i|)) :
    Tendsto (fun n : ℕ => (-1:ℝ)^n * readout w (step^[n] x))
      atTop (𝓝 (∑' i, w i * polarity (x i))) := by
  have eq (n : ℕ) : (-1:ℝ)^n * readout w (step^[n] x) =
      ∑' i, w i * clip (2^n*x i) := by
    rw [readout, ← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [iterate, signed]
    have sq : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    linear_combination w i * clip (2^n*x i) * sq
  simp_rw [eq]
  refine tendsto_tsum_of_dominated_convergence hw (fun i => ?_) (Eventually.of_forall fun n i => ?_)
  · apply tendsto_const_nhds.congr'
    filter_upwards [settles (x i)] with n hn
    rw [hn]
  · rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

-- Two copies at amplitude 2⁻ᵏ and one opposite copy at twice that amplitude.
def delayed (k n : ℕ) :=
  2 * clip ((2:ℝ)^n * (1/2^k)) + clip ((2:ℝ)^n * (-(2/2^k)))

theorem onset (k n : ℕ) : delayed k n = if k ≤ n then 1 else 0 := by
  unfold delayed
  have pos : 0 < (2:ℝ)^k := by positivity
  have a : 0 ≤ (2:ℝ)^n * (1/2^k) := by positivity
  rw [mul_neg, oddClip]
  have h : (2:ℝ)^n*(2/2^k) = 2*(2^n*(1/2^k)) := by ring
  rw [h]
  split
  next hk =>
    have big : 1 ≤ (2:ℝ)^n*(1/2^k) := by
      rw [← mul_div_assoc, mul_one, le_div_iff₀ pos, one_mul]
      exact pow_le_pow_right₀ (by norm_num) hk
    rw [clip, min_eq_left big, clip, min_eq_left (by linarith)]
    norm_num
  next hk =>
    have small : 2*((2:ℝ)^n*(1/2^k)) ≤ 1 := by
      rw [← h, ← mul_div_assoc, div_le_iff₀ pos, one_mul, ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [clip, min_eq_right (by linarith), max_eq_right (by linarith), clip,
      min_eq_right small, max_eq_right (by linarith)]
    ring

def triple (k n : ℕ) : ℝ :=
  2 * clip ((-1:ℝ)^n * (2^n * (1/2^k))) +
  clip ((-1:ℝ)^n * (2^n * (-(2/2^k))))

theorem visible (k n : ℕ) : triple k n = if k ≤ n then (-1:ℝ)^n else 0 := by
  unfold triple
  rw [signed, signed, show (2:ℝ) * ((-1)^n * clip (2^n * (1/2^k))) +
    (-1)^n * clip (2^n * (-(2/2^k))) = (-1)^n * delayed k n by unfold delayed; ring, onset]
  split <;> ring

theorem schedule (a : ℕ → ℝ) (n : ℕ) :
    (∑' k, a k * delayed k n) = ∑ k ∈ Finset.range (n+1), a k := by
  rw [tsum_eq_sum (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro k hk
    simp [onset, Nat.le_of_lt_succ (Finset.mem_range.mp hk)]
  · intro k hk
    simp only [Finset.mem_range] at hk
    simp [onset, show ¬ k ≤ n by omega]

theorem programmed (a : ℕ → ℝ) (n : ℕ) :
    (∑' k, a k * triple k n) = (-1:ℝ)^n * ∑ k ∈ Finset.range (n+1), a k := by
  rw [← schedule, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [visible, onset]
  split <;> ring

end DeepThought.ObserverOnset
