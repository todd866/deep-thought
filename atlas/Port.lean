import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace DeepThought.Port
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def mix (g h : K) (v : K × K) := (g*v.1+h*v.2, h*v.1-g*v.2)

theorem inverse (g h : K) (unit : g^2+h^2=1) (v : K × K) :
    mix g h (mix g h v) = v := by
  apply Prod.ext <;> simp only [mix]
  · linear_combination v.1*unit
  · linear_combination v.2*unit

theorem energy (g h : K) (unit : g^2+h^2=1) (v : K × K) :
    (mix g h v).1^2+(mix g h v).2^2 = v.1^2+v.2^2 := by
  simp only [mix]
  linear_combination (v.1^2+v.2^2)*unit

theorem bypass (g h a : K) (unit : g^2+h^2=1) :
    ∃ v : K × K, mix g h v = (a,0) ∧ v.1^2+v.2^2 = a^2 := by
  exact ⟨mix g h (a,0), inverse g h unit _, by simpa using energy g h unit (a,0)⟩

/-- Exact squared gain on any finite collection of active modes. -/
theorem gain {I : Type} (s : Finset I) (g : I → K) (B : K) (hb : 0 ≤ B) :
    (∀ q : I → K, (∑ i ∈ s, g i*q i)^2 ≤ B*(∑ i ∈ s, (q i)^2)) ↔
    (∑ i ∈ s, (g i)^2) ≤ B := by
  constructor
  · intro h
    have a := h g
    simp only [← sq] at a
    by_contra! bad
    rw [sq] at a
    exact (not_le.mpr (mul_lt_mul_of_pos_right bad (lt_of_le_of_lt hb bad))) a
  · intro h q
    exact (Finset.sum_mul_sq_le_sq_mul_sq s g q).trans
      (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end DeepThought.Port

namespace DeepThought.Port
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A fixed positive leakage budget allows peaks beyond any given ceiling.
N equal fluid coefficients a = M/N cost N*a² while their sum is M. -/
theorem leak (M ε N : K) (hn : 0 < N) (large : M^2 ≤ N*ε^2) :
    ∃ a : K, N*a = M ∧ N*a^2 ≤ ε^2 := by
  refine ⟨M/N, mul_div_cancel₀ _ hn.ne', ?_⟩
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, ← sq, ← mul_pow, mul_div_cancel₀ _ hn.ne']
  exact large

end DeepThought.Port
