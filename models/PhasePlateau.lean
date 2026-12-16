import PhaseBasin
import Mathlib.Tactic.FieldSimp

/-! Small lifted errors cannot change integer branch. -/
namespace DeepThought.PhasePlateau
open PhaseDrift PhaseBasin Filter Topology Finset
noncomputable section
variable {x : ℕ → ℝ} {k : ℕ} {s B : ℝ}

theorem branch (h : ∀ i, ∃ z : ℤ, residual k x i = z)
    (bound : ∀ i, |x i| ≤ B) (narrow : 4*B < 1) :
    ∃ z : ℤ, residual k x = fun _ => (z : ℝ) := by
  choose z hz using h
  have eq (i : ℕ) : z (i+1) = z i := by
    have a := congrFun (slide k x) i
    simp only [diff,triple,hz] at a
    have b := abs_le.mp (bound i)
    have c := abs_le.mp (bound (i+k))
    have d := abs_le.mp (bound (i+k+1))
    have lo : (z i : ℝ) - 1 < z (i+1) := by linarith
    have hi : (z (i+1) : ℝ) < z i + 1 := by linarith
    have l : z i - 1 < z (i+1) := by exact_mod_cast lo
    have u : z (i+1) < z i + 1 := by exact_mod_cast hi
    omega
  refine ⟨z 0,?_⟩
  funext i
  rw [hz]
  have a : z i = z 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (eq i).trans ih
  rw [a]

theorem plateau (h : residual k x = fun _ => s) (bound : ∀ i, |x i| ≤ B) (hk : 1 < k) :
    Tendsto x atTop (𝓝 (s/(1-(k:ℝ)))) := by
  have inc := increments h bound
  have gap : ∀ j : ℕ, Tendsto (fun i => x (i+j)-x i) atTop (𝓝 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have a := ((tendsto_add_atTop_iff_nat j).mpr inc).add ih
      rw [zero_add] at a
      refine a.congr' (Eventually.of_forall fun i => ?_)
      change (x (i+j+1)-x (i+j))+(x (i+j)-x i) = x (i+j.succ)-x i
      rw [show i+j.succ = i+j+1 by omega]
      ring
  have total : ∀ n : ℕ, Tendsto (fun i => ∑ j ∈ range n, (x (i+j)-x i)) atTop (𝓝 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simpa only [sum_range_succ,add_zero] using ih.add (gap n)
  have nz : 1-(k:ℝ) ≠ 0 := by
    have e : (1:ℝ) < k := by exact_mod_cast hk
    linarith
  have lim := ((tendsto_const_nhds (x := s)).sub ((gap k).sub (total k))).div_const (1-(k:ℝ))
  rw [sub_zero,sub_zero] at lim
  refine lim.congr' (Eventually.of_forall fun i => ?_)
  have a := congrFun h i
  simp only [PhaseDrift.residual] at a
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  apply (div_eq_iff nz).mpr
  linarith

end
end DeepThought.PhasePlateau
