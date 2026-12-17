import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Normed.Group.FunctionSeries
import JointReturn
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace DeepThought.Dephasing
open JointReturn Filter Real Set
open scoped Topology
noncomputable section

theorem rigid {G Y : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [TopologicalSpace Y] [T2Space Y]
    (p : ℝ → G) (law : ∀ t s u, p (t-s+u) = p t - p s + p u)
    (f : G → Y) (hf : Continuous f) (y : Y)
    (limit : Tendsto (fun t => f (p t)) atTop (𝓝 y)) (u : ℝ) : f (p u) = y := by
  by_contra ne
  obtain ⟨U,V,op,ov,a,b,d⟩ := t2_separation ne
  obtain ⟨B,_,hit⟩ := returns p law (f ⁻¹' U) (op.preimage hf) u a
  obtain ⟨T,h⟩ := eventually_atTop.1 (limit.eventually (ov.mem_nhds b))
  obtain ⟨t,ht,w⟩ := hit T
  exact Set.disjoint_left.mp d w (h t ht.1)

local instance : CompactSpace Angle := by
  exact @AddCircle.compactSpace (2 * π) ⟨by positivity⟩

theorem phase_law (t s u : ℝ) : phases (t-s+u) = phases t - phases s + phases u := by
  funext k
  simp only [phases,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,Angle.coe_add,Angle.coe_sub]

def mean (z : Space) : ℝ := ∫ w in (0:ℝ)..1, Angle.cos (z (w^2))

theorem integral (t : ℝ) : mean (phases t) = ∫ w in (0:ℝ)..1, cos (w*t) := by
  have h (w : ℝ) : cos (|w| * t) = cos (w*t) := by
    rcases le_total 0 w with a|a
    · rw [abs_of_nonneg a]
    · rw [abs_of_nonpos a,neg_mul,cos_neg]
  simp only [mean,phases,Angle.cos_coe,Real.sqrt_sq_eq_abs,h]

theorem initial : mean (phases 0) = 1 := by
  rw [integral]
  simp

theorem sinc {t : ℝ} (ht : t ≠ 0) : mean (phases t) = sin t / t := by
  rw [integral,intervalIntegral.integral_comp_mul_right cos ht,integral_cos]
  simp [div_eq_mul_inv,mul_comm]

theorem decay : Tendsto (fun t => mean (phases t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [eventually_gt_atTop (1/e)] with t ht
  have pos : 0 < t := lt_trans (by positivity) ht
  rw [Real.dist_eq,sub_zero,sinc pos.ne',abs_div,abs_of_pos pos]
  exact (div_lt_iff₀ pos).mpr (lt_of_le_of_lt (abs_sin_le_one t)
    (by linarith [(div_lt_iff₀ he).mp ht]))

theorem no_continuous_representation (f : Space → ℝ) (hf : Continuous f) :
    ¬ ∀ t, f (phases t) = mean (phases t) := by
  intro h
  have lim : Tendsto (fun t => f (phases t)) atTop (𝓝 0) := by
    simp_rw [h]
    exact decay
  have e := rigid phases phase_law f hf 0 lim 0
  rw [h,initial] at e
  norm_num at e

theorem late_error (f : Space → ℝ) (hf : Continuous f) (start : f (phases 0) = 1)
    (e : ℝ) (small : e < 1) (T : ℝ) :
    ∃ t ≥ T, e < f (phases t) - mean (phases t) := by
  let U := {z | (1+e)/2 < f z}
  have op : IsOpen U := isOpen_lt continuous_const hf
  have a : phases 0 ∈ U := by
    change (1+e)/2 < f (phases 0)
    linarith
  obtain ⟨B,_,hit⟩ := returns phases phase_law U op 0 a
  obtain ⟨S,h⟩ := eventually_atTop.1 (decay.eventually
    (gt_mem_nhds (show (0:ℝ) < (1-e)/2 by linarith)))
  obtain ⟨t,ht,w⟩ := hit (max T S)
  obtain ⟨l,r⟩ := max_le_iff.mp ht.1
  have y : mean (phases t) < (1-e)/2 := h t r
  change (1+e)/2 < f (phases t) at w
  exact ⟨t,l,by linarith⟩

theorem finite_bank {ι : Type*} [Fintype ι] (ω a : ι → ℝ)
    (norm : ∑ i, a i = 1) (e : ℝ) (small : e < 1) (T : ℝ) :
    ∃ t ≥ T, e < (∑ i, a i * cos (ω i * t)) - mean (phases t) := by
  let f := fun z : Space => ∑ i, a i * Angle.cos (z ((ω i)^2))
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (Angle.continuous_cos.comp (continuous_apply _))
  have start : f (phases 0) = 1 := by simpa [f,phases] using norm
  obtain ⟨t,l,g⟩ := late_error f hf start e small T
  have h (w : ℝ) : cos (|w| * t) = cos (w*t) := by
    rcases le_total 0 w with x|x
    · rw [abs_of_nonneg x]
    · rw [abs_of_nonpos x,neg_mul,cos_neg]
  exact ⟨t,l,by simpa only [f,phases,Angle.cos_coe,Real.sqrt_sq_eq_abs,h] using g⟩

theorem infinite_revival (ω a : ℕ → ℝ) (ha : Summable (fun i => |a i|))
    (norm : ∑' i, a i = 1) (e : ℝ) (small : e < 1) (T : ℝ) :
    ∃ t ≥ T, e < ∑' i, a i * cos (ω i * t) := by
  let f := fun z : Space => ∑' i, a i * Angle.cos (z ((ω i)^2))
  have hf : Continuous f := by
    refine continuous_tsum (f := fun i (z : Space) => a i * Angle.cos (z ((ω i)^2)))
      (fun i => continuous_const.mul (Angle.continuous_cos.comp (continuous_apply _))) ha ?_
    intro i z
    have bound (x : Angle) : |Angle.cos x| ≤ 1 := by
      induction x using Angle.induction_on
      rw [Angle.cos_coe]
      exact abs_cos_le_one _
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (bound _)
  have start : f (phases 0) = 1 := by simpa [f,phases] using norm
  have op : IsOpen {z | e < f z} := isOpen_lt continuous_const hf
  have hit : phases 0 ∈ {z | e < f z} := by change e < f (phases 0); rwa [start]
  obtain ⟨_,_,r⟩ := returns phases phase_law _ op 0 hit
  obtain ⟨t,ht,g⟩ := r T
  change e < f (phases t) at g
  have h (w : ℝ) : cos (|w| * t) = cos (w*t) := by
    rcases le_total 0 w with x|x
    · rw [abs_of_nonneg x]
    · rw [abs_of_nonpos x,neg_mul,cos_neg]
  exact ⟨t,ht.1,by simpa only [f,phases,Angle.cos_coe,Real.sqrt_sq_eq_abs,h] using g⟩

abbrev Bank := ℕ → ℝ × ℝ

def turn (t : ℝ) (x : Bank) : Bank := fun n =>
  let θ := 4*((n:ℝ)+1)*t
  (cos θ * (x n).1 - sin θ * (x n).2, sin θ * (x n).1 + cos θ * (x n).2)

def errorSq (x y : Bank) (n : ℕ) := ((x n).1-(y n).1)^2 + ((x n).2-(y n).2)^2

theorem group_law (s t : ℝ) (x : Bank) : turn s (turn t x) = turn (s+t) x := by
  funext n
  simp only [turn,mul_add (4*((n:ℝ)+1)) s t,cos_add,sin_add]
  congr 1 <;> ring

theorem reversible (t : ℝ) (x : Bank) : turn (-t) (turn t x) = x := by
  rw [group_law,neg_add_cancel]
  funext n
  simp [turn]

theorem isometry (t : ℝ) (x y : Bank) (n : ℕ) :
    errorSq (turn t x) (turn t y) n = errorSq x y n := by
  simp only [errorSq,turn]
  linear_combination (((x n).1-(y n).1)^2 + ((x n).2-(y n).2)^2) * Real.sin_sq_add_cos_sq (4*((n:ℝ)+1)*t)

theorem uniform_stability (δ t : ℝ) (x y : Bank) :
    (∀ n, errorSq (turn t x) (turn t y) n ≤ δ) ↔ ∀ n, errorSq x y n ≤ δ := by
  simp only [isometry]

end
end DeepThought.Dephasing
