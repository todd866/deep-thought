import PhaseDrift
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Ring

/-! Bounded real lifts of the sliding recurrence. -/
namespace DeepThought.PhaseBasin
open PhaseDrift Filter Topology Finset
noncomputable section

variable {x : ℕ → ℝ} {k : ℕ} {s B : ℝ}

def energy (k : ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  (∑ j ∈ range k, x (i+j)^2) - x (i+k)^2

theorem balance (h : residual k x = fun _ => s) (i : ℕ) :
    energy k x i - energy k x (i+1) = 2*(x (i+k+1)-x (i+k))^2 := by
  have e := congrFun (slide k x) i
  rw [h] at e
  simp only [diff,triple,sub_self] at e
  have t : x i = 2*x (i+k) - x (i+k+1) := by linarith
  have eq : ∀ n : ℕ, (∑ j ∈ range n, x (i+j)^2) - (∑ j ∈ range n, x (i+1+j)^2)
      = x i ^2 - x (i+n)^2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,show i+1+n = i+n.succ by omega]
      linarith
  unfold energy
  rw [show i+1+k = i+k+1 by omega]
  have a := eq k
  rw [t] at a
  linarith

theorem finite_cost (h : residual k x = fun _ => s) (bound : ∀ i, |x i| ≤ B) (n : ℕ) :
    (∑ i ∈ range n, (x (i+k+1)-x (i+k))^2) ≤ (energy k x 0 + B^2)/2 := by
  have tel : ∀ j : ℕ, energy k x 0 - energy k x j =
      2 * ∑ i ∈ range j, (x (i+k+1)-x (i+k))^2 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ]
      linarith [balance h j]
  have low : -B^2 ≤ energy k x n := by
    unfold energy
    have b := pow_le_pow_left₀ (abs_nonneg _) (bound (n+k)) 2
    rw [sq_abs] at b
    have p : 0 ≤ ∑ j ∈ range k, x (n+j)^2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith
  linarith [tel n]

theorem increments (h : residual k x = fun _ => s) (bound : ∀ i, |x i| ≤ B) :
    Tendsto (diff x) atTop (𝓝 0) := by
  have hs : Summable (fun i => (x (i+k+1)-x (i+k))^2) := by
    apply summable_of_sum_le (c := (energy k x 0 + B^2)/2) (fun i => sq_nonneg _)
    intro u
    have sub : u ⊆ range (u.sup id + 1) := fun i hi =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
      (finite_cost h bound _)
  apply (tendsto_add_atTop_iff_nat k).mp
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hs.tendsto_atTop_zero.eventually (gt_mem_nhds (pow_pos he 2))] with i hi
  rw [Real.dist_eq,sub_zero]
  change (x (i+k+1)-x (i+k))^2 < ε^2 at hi
  unfold diff
  nlinarith [sq_abs (x (i+k+1)-x (i+k)),abs_nonneg (x (i+k+1)-x (i+k))]

end
end DeepThought.PhaseBasin
