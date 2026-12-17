import ObserverEntropy
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace DeepThought.ObserverBinary
open Real Finset
open ObserverNoiseless (sample samplePos)

def potential (t : ℝ) := (t - sin t)/2
def weight (i : ℕ) := sin (sample (i+1)) - sin (sample i)/2

theorem angle (n : ℕ) : 0 ≤ sample n := by
  induction n with
  | zero => rw [sample]; positivity
  | succ n ih => rw [sample]; positivity

theorem weightStep (i : ℕ) : 0 ≤ weight i ∧
    weight i ≤ potential (sample i) - potential (sample (i+1)) := by
  have h : sin (sample i) = 2 * sin (sample (i+1)) * cos (sample (i+1)) := by
    rw [← sin_two_mul, sample, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  unfold weight potential
  constructor
  · nlinarith [mul_nonneg (samplePos (i+1)).le (sub_nonneg.mpr (cos_le_one (sample (i+1))))]
  · have a := sin_le (angle (i+1))
    rw [sample] at a ⊢
    linarith

theorem budget (n : ℕ) : ∑ i ∈ range n, weight i ≤ 1/2 := by
  have h : (∑ i ∈ range n, weight i) ≤ potential (sample 0) - potential (sample n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; linarith [(weightStep n).2]
  unfold potential at h
  rw [sample, sin_pi_div_two] at h
  linarith [sin_le (angle n), pi_lt_four]

theorem stable (n : ℕ) (e : ℕ → ℝ) (E : ℝ) (pos : 0 ≤ E)
    (close : ∀ i < n, |e i| ≤ E) :
    |∑ i ∈ range n, weight i * e i| ≤ E/2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range n, weight i * E := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (weightStep i).1]
      exact mul_le_mul_of_nonneg_left (close i (mem_range.mp hi)) (weightStep i).1
    _ ≤ E/2 := by rw [← sum_mul]; nlinarith [budget n]

theorem recover (y Y A P d R E : ℝ) (prior : |A-P-d| ≤ 5*E/8)
    (drift : |y-A| ≤ E/8) (size : |d| ≤ R) :
    |y-P| ≤ R+E ∧ (|Y-y| ≤ E/8 → |Y-A| ≤ E/4 ∧ |Y-P-d| ≤ E) := by
  rw [abs_le] at prior drift size
  constructor
  · rw [abs_le]; constructor <;> linarith
  · intro h
    rw [abs_le] at h
    rw [abs_le, abs_le]
    constructor <;> constructor <;> linarith

end DeepThought.ObserverBinary
