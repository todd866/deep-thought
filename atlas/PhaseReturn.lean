import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DeepThought.PhaseReturn
open Real Set
noncomputable section

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
abbrev Phase := AddCircle (1 : ℝ)
def ratio : ℝ := √(7/2) / √2

theorem radical : ratio = √7 / 2 := by
  unfold ratio
  rw [Real.sqrt_div (by norm_num),div_div,← sq,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem independent : Irrational ratio := by
  rw [radical]
  simpa using (Nat.Prime.irrational_sqrt (show Nat.Prime 7 by decide)).div_natCast
    (show (2:ℕ) ≠ 0 by norm_num)

theorem criterion (a : ℝ) :
    DenseRange (fun n : ℕ => n • (a : Phase)) ↔ Irrational a := by
  rw [← denseRange_zsmul_iff_nsmul, AddCircle.denseRange_zsmul_coe_iff]
  simp

theorem reach (a : ℝ) (ha : Irrational a) (x : Phase)
    (U : Set Phase) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ n : ℕ, x + n • (a : Phase) ∈ U := by
  have surj : Function.Surjective (fun y : Phase => x + y) :=
    fun z => ⟨z - x, by simp⟩
  exact (surj.denseRange.comp ((criterion a).mpr ha)
    (continuous_const.add continuous_id)).exists_mem_open ho hu

theorem bounded_wait (a : ℝ) (ha : Irrational a)
    (U : Set Phase) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ B : ℕ, ∀ x : Phase, ∃ n : ℕ, n ≤ B ∧ x + n • (a : Phase) ∈ U := by
  let V := fun n : ℕ => (fun x : Phase => x + n • (a : Phase)) ⁻¹' U
  have cover : univ ⊆ ⋃ n, V n := by
    intro x _
    obtain ⟨n,h⟩ := reach a ha x U ho hu
    exact mem_iUnion.mpr ⟨n,h⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V
    (fun _ => ho.preimage (continuous_id.add continuous_const)) cover
  refine ⟨s.sup id, fun x => ?_⟩
  obtain ⟨n,hn,h⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨n,Finset.le_sup (f := id) hn,h⟩

theorem harmonic (x : Phase) (n : ℕ) : x + n • ((2 : ℝ) : Phase) = x := by
  have h : ((2 : ℝ) : Phase) = 0 := by
    rw [show (2:ℝ) = 1+1 by norm_num, AddCircle.coe_add, AddCircle.coe_period, add_zero]
  rw [h,smul_zero,add_zero]

theorem network_window (U : Set Phase) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ B : ℕ, ∀ x : Phase, ∃ n : ℕ, n ≤ B ∧ x + n • (ratio : Phase) ∈ U :=
  bounded_wait ratio independent U ho hu

theorem finite_imitation (a : ℝ) (N : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ q : ℚ, ¬DenseRange (fun n : ℕ => n • ((q : ℝ) : Phase)) ∧
      ∀ n : ℕ, n ≤ N → |(n:ℝ)*q - n*a| < ε := by
  have h : 0 < ε/((N:ℝ)+1) := by positivity
  obtain ⟨q,l,u⟩ := exists_rat_btwn (show a < a + ε/((N:ℝ)+1) by linarith)
  refine ⟨q,?_,?_⟩
  · rw [criterion]
    intro irr
    exact irr ⟨q,rfl⟩
  · intro n hn
    have m : (n:ℝ) ≤ N := by exact_mod_cast hn
    have small := (lt_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp
      (show (q:ℝ)-a < ε/((N:ℝ)+1) by linarith)
    rw [← mul_sub,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr l.le))]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ N+1 by linarith)
      (sub_nonneg.mpr l.le)) (by linarith)

end
end DeepThought.PhaseReturn
