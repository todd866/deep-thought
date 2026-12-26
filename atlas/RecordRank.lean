import Mathlib

namespace DeepThought.RecordRank
open Finset
noncomputable section
variable {k r : ℕ}

-- k future observables on r ≤ k states admit a constant contrast.
theorem constantMix (hr : 0 < r) (hk : r ≤ k) (x : Fin k → Fin r → ℝ) :
    ∃ v : Fin k → ℝ, v ≠ 0 ∧ ∃ C : ℝ, ∀ s, ∑ j, v j * x j s = C := by
  let o : Fin r := ⟨0,hr⟩
  let y : Fin k → Fin (r-1) → ℝ := fun j s =>
    x j ⟨s.val+1,by omega⟩ - x j o
  have dep : ¬ LinearIndependent ℝ y := by
    intro h
    have b : k ≤ r-1 := by simpa using h.fintype_card_le_finrank
    omega
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨v,hv,j,hj⟩ := dep
  refine ⟨v,fun h => hj (by simp [h]),∑ i, v i * x i o,?_⟩
  intro s
  by_cases h : s.val = 0
  · rw [show s = o from Fin.ext h]
  · let t : Fin (r-1) := ⟨s.val-1, by omega⟩
    have e : (⟨t.val+1, by dsimp [t]; omega⟩ : Fin r) = s :=
      Fin.ext (by dsimp [t]; omega)
    apply sub_eq_zero.mp
    simpa [sum_apply,y,e,mul_sub,sum_sub_distrib] using congrFun hv t

theorem centered (a u w ε : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hu : |u| ≤ ε) (hw : |w| ≤ ε) :
    |(1-a)*u - a*w| ≤ ε := by
  calc
    _ ≤ |(1-a)*u| + |a*w| := abs_sub _ _
    _ = (1-a)*|u| + a*|w| := by rw [abs_mul, abs_mul,abs_of_nonneg (sub_nonneg.mpr hb),abs_of_nonneg ha]
    _ ≤ (1-a)*ε + a*ε := add_le_add (mul_le_mul_of_nonneg_left hu (by linarith))
      (mul_le_mul_of_nonneg_left hw ha)
    _ = ε := by ring

theorem inverseBound (B : Fin k → Fin k → ℝ) (v z : Fin k → ℝ)
    (reconstruct : ∀ i, v i = ∑ j, B i j * z j)
    (ε : ℝ) (small : ∀ j, |z j| ≤ ε) :
    ∑ i, |v i| ≤ (∑ i, ∑ j, |B i j|) * ε := by
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [reconstruct, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (small j) (abs_nonneg _)

theorem rejection (B : Fin k → Fin k → ℝ) (v z : Fin k → ℝ)
    (norm : ∑ i, |v i| = 1) (reconstruct : ∀ i, v i = ∑ j, B i j * z j)
    (ε : ℝ) (reject : (∑ i, ∑ j, |B i j|) * ε < 1) :
    ∃ j, ε < |z j| := by
  by_contra! small
  exact (not_lt_of_ge ((norm ▸ inverseBound B v z reconstruct ε small) :
    (1:ℝ) ≤ (∑ i, ∑ j, |B i j|) * ε)) reject

end
end DeepThought.RecordRank
