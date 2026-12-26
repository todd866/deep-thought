import Mathlib

namespace DeepThought.ParityClock
open Finset Module
noncomputable section

-- The two diagonal blocks of the covariance, up to nonzero scalar factors.
variable {n r : ℕ}
abbrev Ix (n : ℕ) := Fin n ⊕ Fin n

def response (a b : ℝ) (v : Ix n → ℝ) : Ix n → ℝ
  | .inl i => a * v (.inl i)
  | .inr i => b * (((n:ℝ)+1)*v (.inr i) - ∑ j, v (.inr j))

theorem recover (v : Fin n → ℝ) (i : Fin n) :
    let w := fun j => ((n:ℝ)+1)*v j - ∑ k, v k
    w i + ∑ j, w j = ((n:ℝ)+1)*v i := by
  simp [sum_sub_distrib, ← mul_sum]
  ring

theorem noKernel (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (v : Ix n → ℝ) (h : ∀ i, response a b v i = 0) : v = 0 := by
  have zero (i : Fin n) : ((n:ℝ)+1)*v (.inr i) - ∑ j, v (.inr j) = 0 :=
    (mul_eq_zero.mp (h (.inr i))).resolve_left hb
  funext i
  cases i with
  | inl j => exact (mul_eq_zero.mp (h (.inl j))).resolve_left ha
  | inr j =>
    have e := recover (fun k => v (.inr k)) j
    dsimp only at e
    rw [zero, sum_eq_zero (fun i _ => zero i), add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)

-- A centred cross covariance factors through at most r−1 state differences.
theorem states (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hr : 0 < r)
    (x : Ix n → Fin (r-1) → ℝ)
    (through : ∀ v : Ix n → ℝ, ∑ j, v j • x j = 0 →
      ∀ i, response a b v i = 0) : 2*n+1 ≤ r := by
  have li : LinearIndependent ℝ x := by
    apply Fintype.linearIndependent_iff.mpr
    intro v hv j
    rw [noKernel a b ha hb v (through v hv)]
    rfl
  have h : n+n ≤ r-1 := by simpa [Ix] using li.fintype_card_le_finrank
  omega

theorem shared (m h i : ℕ) (hi : i ≤ m) :
    i ≤ h ∧ m-i ≤ h ↔ m-h ≤ i ∧ i ≤ h := by omega
end
end DeepThought.ParityClock
