import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

namespace DeepThought.FluidProbe
open Finset
noncomputable section

/-- Multiply a cardinal polynomial by a high carrier without changing
its values at the probes. -/
def basis (S : Finset ℂ) (N : ℕ) (a z : ℂ) :=
  (z/a)^N * ∏ b ∈ S.erase a, (z-b)/(a-b)

theorem hit (S : Finset ℂ) (N : ℕ) (a : ℂ) (ha : a ≠ 0) :
    basis S N a a = 1 := by
  unfold basis
  rw [div_self ha,one_pow,one_mul]
  exact prod_eq_one fun b hb => div_self (sub_ne_zero.mpr (mem_erase.mp hb).1.symm)

theorem miss (S : Finset ℂ) (N : ℕ) (a z : ℂ) (hz : z ∈ S) (hne : z ≠ a) :
    basis S N a z = 0 := by
  unfold basis
  rw [prod_eq_zero (mem_erase.mpr ⟨hne,hz⟩) (by simp),mul_zero]

theorem simultaneous (S : Finset ℂ) (N : ℕ) (v : ℂ → ℂ) (z : ℂ)
    (hz : z ∈ S) (nz : z ≠ 0) : (∑ a ∈ S, v a * basis S N a z) = v z := by
  rw [sum_eq_single_of_mem z hz,hit S N z nz,mul_one]
  intro a _ h
  rw [miss S N a z hz h.symm,mul_zero]

/-- Substitution for one spatial mode and an arbitrary continuous
complex frequency integrand, including its temporal phase. -/
theorem band (V : ℝ → ℝ) (smooth : ContDiff ℝ 1 V) (a b k : ℝ)
    (g : ℝ → ℂ) (hg : Continuous g) :
    (∫ y in a..b, (k*deriv V y) • g (k*V y)) =
    ∫ w in (k*V a)..(k*V b), g w := by
  exact intervalIntegral.integral_deriv_smul_comp
    (f := fun y => k*V y) (f' := fun y => k*deriv V y)
    (fun y _ => ((smooth.differentiable (by norm_num) y).hasDerivAt.const_mul k))
    ((continuous_const.mul (smooth.continuous_deriv le_rfl)).continuousOn) hg

theorem telescope (h : ℕ → ℝ) (n : ℕ) :
    h 0 + (∑ j ∈ range n, (h (j+1) - h j)) = h n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← add_assoc, ih, add_sub_cancel]

end
end DeepThought.FluidProbe
