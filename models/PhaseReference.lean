import PhaseSparse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Independent algebra and counting checks for the ternary reference test. -/
namespace DeepThought.PhaseReference
open PhaseSparse Finset

theorem absorb {G : Type*} [AddCommGroup G] (x : ℕ → G) (a b s : G) (k : ℕ)
    (hs : k • s = 0) :
    measure x a (b+s) 0 = measure x a b 0 ∧
    measure x a (b+s) k = measure x a b k ∧
    measure x a (b+s) (k+1) = measure x a b (k+1) + s := by
  simp [PhaseSparse.measure,smul_add,add_smul,hs,add_assoc]

/-- Multiplicity in a consecutive interval of length 3m+1. -/
theorem count (m a r : ℕ) :
    (∑ i ∈ range (3*m+1), if (a+i)%3 = r%3 then 1 else 0) =
    m + (if a%3 = r%3 then 1 else 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3*(m+1)+1 = 3*m+1+1+1+1 by omega,sum_range_succ,sum_range_succ,
      sum_range_succ,ih]
    split_ifs <;> omega

/-- The only excess term of a shifted branch after telescoping. -/
theorem branch (m i p : ℤ) :
    (1-(3*m+1+i-p))%3 = (p-i)%3 := by omega

noncomputable section
def mix (w p : ℝ) := 1/3+w*(p-1/3)

theorem iterate (a b p : ℝ) : mix a (mix b p) = mix (a*b) p := by
  unfold mix
  ring

theorem ceiling (k p : ℝ) (hk : 1 < k) (hp : p ≤ 1/2) :
    mix (1/k) (mix (1/k) (mix (1/k) p)) ≤ 1/3+1/(6*k^3) := by
  rw [iterate,iterate]
  have pos : 0 < k := by linarith
  unfold mix
  field_simp
  linarith

theorem lattice (k : ℝ) (hk : 1 < k) :
    mix (1/k) (mix (2/(k+1)) (1/2)) = 1/3 + 1/(3*k*(k+1)) := by
  have pos : 0 < k := by linarith
  have pos' : 0 < k+1 := by linarith
  unfold mix
  field_simp
  ring

theorem gap (k : ℝ) (hk : 1 < k) :
    1/3+1/(6*k^3) < 1/3+1/(3*k*(k+1)) := by
  have pos : 0 < k := by linarith
  have pos' : 0 < k+1 := by linarith
  apply add_lt_add_right
  field_simp
  nlinarith [mul_pos (sub_pos.mpr hk) pos]

end
end DeepThought.PhaseReference
