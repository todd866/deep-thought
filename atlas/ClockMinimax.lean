import Mathlib
import ClockWindow
namespace DeepThought.ClockMinimax
open DeepThought.ClockCompletion DeepThought.DyadicClock DeepThought.ClockMean
  DeepThought.ClockRadius DeepThought.ClockWindow Filter Topology
noncomputable section

-- W = r+1. The score is total squared loss before division by W.
def amp (i : ℕ) := 2 * weight i
def countMax (r i : ℕ) := (↑(r / dial (i+1)) : ℝ) + 1
def best (r i : ℕ) := countMax r i * amp i / ((r:ℝ)+1)
def risk (r i : ℕ) (c m : ℝ) :=
  ((r:ℝ)+1)*c^2 + m*(amp i^2 - 2*amp i*c)
def optimum (d r : ℕ) :=
  ∑ i ∈ Finset.range d, risk r i (best r i) (countMax r i)

def score (d s r : ℕ) (f : ℝ → ℕ → ℝ) (x : ℝ) :=
  ∑ n ∈ Finset.range (r+1), ∑ i ∈ Finset.range d,
    (f ((↑(s+n+1):ℝ)*x) i - (if dial (i+1) ∣ s+n+1 then amp i else 0))^2

theorem gridScore (d s r k : ℕ) (f : ℝ → ℕ → ℝ) :
    score d s r f ((1:ℝ)/2^k) =
    ∑ n ∈ Finset.range (r+1), error d (f (grid k (s+n+1))) (move dial k (s+n+1) bank) := by
  unfold score error
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : dial (i+1) ∣ s+n+1 <;>
    simp [grid,pulse,signed,active,h,amp,div_eq_mul_inv,two_mul]

private theorem prefixLoss (N i : ℕ) (c : ℝ) :
    ∑ n ∈ Finset.range N, (c - (if dial (i+1) ∣ n+1 then amp i else 0))^2 =
      (N:ℝ)*c^2 + ↑(N / dial (i+1)) * (amp i^2 - 2*amp i*c) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Nat.succ_div]
    by_cases h : dial (i+1) ∣ N+1 <;> simp [h] <;> ring

def hitsIn (s r i : ℕ) := (↑((s+(r+1))/dial (i+1)):ℝ) - ↑(s/dial (i+1))

theorem constantScore (d s r : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    score d s r (fun _ => c) x =
    ∑ i ∈ Finset.range d, risk r i (c i) (hitsIn s r i) := by
  unfold score
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h := prefixLoss (s+(r+1)) i (c i)
  rw [Finset.sum_range_add,prefixLoss] at h
  unfold risk hitsIn
  push_cast at h
  linarith

private theorem half (r i : ℕ) (hr : 0 < r) : 2 * countMax r i ≤ (r:ℝ)+1 := by
  have h : r / dial (i+1) ≤ r / 3 := Nat.div_le_div_left (by unfold dial; omega) (by decide)
  unfold countMax
  exact_mod_cast (show 2 * (r / dial (i+1) + 1) ≤ r+1 by omega)

theorem achieve (d s r : ℕ) (hr : 0 < r) (x : ℝ) :
    score d s r (fun _ => best r) x ≤ optimum d r := by
  rw [constantScore]
  apply Finset.sum_le_sum
  intro i _
  have h : hitsIn s r i ≤ countMax r i := by
    unfold hitsIn countMax
    rw [sub_le_iff_le_add']
    exact_mod_cast cap s r (dial (i+1)) (by unfold dial; omega)
  unfold risk
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right h
  unfold best
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (amp i)) (sub_nonneg.mpr (half r i hr))]

private theorem minimumRisk (r i : ℕ) (c : ℝ) :
    risk r i (best r i) (countMax r i) ≤ risk r i c (countMax r i) := by
  have e : risk r i c (countMax r i) - risk r i (best r i) (countMax r i) =
      ((r:ℝ)+1)*(c-best r i)^2 := by
    unfold risk best
    field_simp
    ring
  exact sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤ ((r:ℝ)+1)*(c-best r i)^2))

def fits (d r : ℕ) (f : ℝ → ℕ → ℝ) (E : ℝ) :=
  ∀ s k : ℕ, grid k (s+(r+1)) ≤ 1 → score d s r f ((1:ℝ)/2^k) ≤ E

theorem necessary (d r : ℕ) (f : ℝ → ℕ → ℝ) (hf : ContinuousAt f 0)
    (E : ℝ) (bound : fits d r f E) : optimum d r ≤ E := by
  let s := (dial d).factorial - 1
  have h0 : score d s r f 0 = score d s r (fun _ => f 0) 0 := by simp [score]
  have low : optimum d r ≤ score d s r f 0 := by
    rw [h0,constantScore]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hit : dial (i+1) ∣ s+1 := by
      unfold s
      rw [Nat.sub_add_cancel (Nat.factorial_pos _)]
      exact Nat.dvd_factorial (by unfold dial; omega) (by unfold dial; omega)
    have eq : hitsIn s r i = countMax r i := by
      unfold hitsIn countMax
      rw [hits _ _ _ (by unfold dial; omega) hit]
      push_cast
      ring
    rw [eq]
    exact minimumRisk _ _ _
  have cont : ContinuousAt (score d s r f) 0 := by
    unfold score
    unfold ContinuousAt
    apply tendsto_finsetSum
    intro n _
    apply tendsto_finsetSum
    intro i _
    have a : ContinuousAt (fun x : ℝ => f ((↑(s+n+1):ℝ)*x)) 0 :=
      ContinuousAt.comp (f:=fun x : ℝ => (↑(s+n+1):ℝ)*x) (by simpa using hf) (by fun_prop)
    exact (((continuous_apply i).continuousAt.comp a).sub continuousAt_const).pow 2
  have lim : Tendsto (fun k : ℕ => (1:ℝ)/2^k) atTop (𝓝 0) := by
    simp_rw [one_div,← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have small := (lim.const_mul (↑(s+(r+1)):ℝ))
  rw [mul_zero] at small
  apply low.trans
  apply le_of_tendsto (cont.tendsto.comp lim)
  filter_upwards [small.eventually (gt_mem_nhds zero_lt_one)] with k hk
  apply bound s k
  simpa [grid,div_eq_mul_inv] using hk.le

theorem minimax (d r : ℕ) (hr : 0 < r) (E : ℝ) :
    (∃ f, ContinuousAt f 0 ∧ fits d r f E) ↔ optimum d r ≤ E := by
  constructor
  · rintro ⟨f,hf,h⟩
    exact necessary d r f hf E h
  · intro h
    exact ⟨fun _ => best r,continuousAt_const,fun s _ _ => (achieve d s r hr _).trans h⟩

theorem harmonicFloor (d r : ℕ) (hr : 0 < r) : peak d ≤ 2 * optimum d r := by
  unfold peak optimum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have sq : amp i ^ 2 = 4 / ((i:ℝ)+1) := by
    unfold amp weight
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  rw [← sq]
  have h : 1 ≤ countMax r i := by unfold countMax; simp
  apply le_trans (show amp i ^ 2 ≤ countMax r i * amp i ^ 2 from
    le_mul_of_one_le_left (sq_nonneg _) h)
  have b := mul_nonneg (sq_nonneg (amp i))
    (sub_nonneg.mpr (half r i hr))
  unfold risk best
  field_simp
  linarith
end
end DeepThought.ClockMinimax
