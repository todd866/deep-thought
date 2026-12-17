import ObserverBinary

noncomputable section
namespace DeepThought.ObserverFrame
open Finset

variable {d n : ℕ}

def synth (v : Fin d → ℝ) (B : Fin d → Fin n → ℝ) (t : Fin n) :=
  ∑ i, v i * B i t

theorem dual (v : Fin d → ℝ) (B : Fin d → Fin n → ℝ) (e : Fin n → ℝ) :
    (∑ i, v i * ∑ t, B i t * e t) = ∑ t, synth v B t * e t := by
  simp only [synth, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem energy (v : Fin d → ℝ) (B : Fin d → Fin n → ℝ)
    (gram : ∀ i j, ∑ t, B i t * B j t = if i = j then (n:ℝ)/2 else 0)
    (signs : ∀ i, (v i)^2 = 1) :
    ∑ t, (synth v B t)^2 = (d:ℝ)*(n:ℝ)/2 := by
  have col (i : Fin d) : ∑ t, B i t * synth v B t = v i * ((n:ℝ)/2) := by
    simp only [synth, mul_sum]
    rw [sum_comm]
    simp_rw [show ∀ j t, B i t * (v j * B j t) = v j * (B i t * B j t) from
      fun j t => by ring, ← mul_sum, gram]
    simp
  simp only [sq]
  rw [← dual]
  simp_rw [col, ← mul_assoc, ← sq, signs, one_mul]
  simp
  ring

theorem noise (B : Fin d → Fin n → ℝ) (e : Fin n → ℝ) (R : ℝ)
    (gram : ∀ i j, ∑ t, B i t * B j t = if i = j then (n:ℝ)/2 else 0)
    (bound : ∀ t, |e t| ≤ R) :
    (∑ i, |∑ t, B i t * e t|)^2 ≤ ((d:ℝ)*n/2) * (n*R^2) := by
  let v := fun i => if 0 ≤ ∑ t, B i t * e t then (1:ℝ) else -1
  have h : ∀ i, (v i)^2 = 1 := by intro i; unfold v; split <;> norm_num
  have a (i : Fin d) : |∑ t, B i t * e t| = v i * ∑ t, B i t * e t := by
    unfold v
    split
    · rw [abs_of_nonneg (by assumption), one_mul]
    · rw [abs_of_neg (by linarith), neg_one_mul]
  have z : ∑ t, e t ^ 2 ≤ n*R^2 := by
    have u : ∑ t, e t ^ 2 ≤ ∑ _ : Fin n, R^2 := by
      apply sum_le_sum
      intro t _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (bound t) _
    simpa using u
  simp_rw [a]
  rw [dual]
  apply (sum_mul_sq_le_sq_mul_sq univ (synth v B) e).trans
  rw [energy v B gram h]
  exact mul_le_mul_of_nonneg_left z (by positivity)

end DeepThought.ObserverFrame
