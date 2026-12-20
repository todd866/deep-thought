import MomentCascade
noncomputable section
namespace DeepThought.MomentTrace
open AlignedTail EchoMoments MomentWidth MomentRoute MomentCascade MomentFreedom Real Finset

theorem convolution {f g : ℕ → ℝ} {u v : ℝ} (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (fun n => ∑ i ∈ range (n+1), f i*g (n-i)) (u*v) := by
  have a := hf.summable.norm
  have b := hg.summable.norm
  rw [← hf.tsum_eq,← hg.tsum_eq,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm a b]
  exact (summable_sum_mul_range_of_summable_mul (summable_mul_of_summable_norm a b)).hasSum

theorem weights (m j : ℕ) : (w j ^ 2)^(m+1) = x (m+1)^j := by
  have h : w j ^ 2 = x j := by
    unfold w x; rw [← pow_mul,mul_comm j 2,pow_mul]; norm_num
  rw [h,x,x,← pow_mul,← pow_mul,mul_comm j]

theorem initialSum (m : ℕ) {a : Bank} (ha : bounded a) :
    HasSum (fun j => x (m+1)^j*a j) (moment a m) := by
  have h : HasSum (fun j => x j ^ (m+1) * a j) (moment a m) := by
    simpa [poly,elim] using MomentWidth.reduce ha 0 m
  convert h using 1
  funext j
  rw [x,x,← pow_mul,← pow_mul,mul_comm j]

def target (b : ℝ) (m : ℕ) := (1-x (m+1))⁻¹*b

theorem response (m : ℕ) {a : Bank} (ha : bounded a) (b t : ℝ) :
    moment (evolve b a t) m =
      target b m + exp ((x (m+1)-1)*t) * (moment a m - target b m) := by
  let q := x (m+1)
  have geo : HasSum (fun j : ℕ => q^j*b) (target b m) :=
    (hasSum_geometric_of_lt_one (positive _).le
      (by linarith [MomentCube.small m] : x (m+1) < 1)).mul_right b
  have delta : HasSum (fun j : ℕ => q^j*(a j-b)) (moment a m-target b m) := by
    simpa only [mul_sub,q] using (initialSum m ha).sub geo
  have kernel : HasSum (fun i : ℕ => (q*t)^i / i.factorial) (exp (q*t)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have h := geo.add ((convolution kernel delta).mul_left (exp (-t)))
  rw [← mul_assoc,← exp_add,show -t+q*t = (x (m+1)-1)*t by unfold q; ring] at h
  rw [← h.tsum_eq]
  apply tsum_congr
  intro n
  rw [weights,evolve,series,mul_add,← mul_assoc]
  change q^n*b + q^n*exp (-t)*_ = q^n*b + exp (-t)*_
  rw [mul_comm (q^n) (exp (-t)),mul_assoc]
  congr 2
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have eq : q^n = q^i*q^(n-i) := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [eq,mul_pow]; ring

theorem snapshot (m : ℕ) {a c : Bank} (ha : bounded a) (hc : bounded c) (b t : ℝ) :
    moment (evolve b a t) m = moment (evolve b c t) m ↔ moment a m = moment c m := by
  rw [response m ha,response m hc,add_right_inj,mul_right_inj' (exp_ne_zero _),sub_left_inj]

theorem neverRepeats {a : Bank} {b : ℝ} (different : ∃ j, a j ≠ b) :
    Function.Injective (evolve b a) := by
  classical
  let j := Nat.find different
  have ne : a j - b ≠ 0 := sub_ne_zero.mpr (Nat.find_spec different)
  have lead (t : ℝ) : series b a j t = a j - b := by
    unfold series
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i hi hn
      have lt : j-i < j := by have u := mem_range.mp hi; omega
      have h : a (j-i) = b := by
        by_contra h
        exact (Nat.find_min different lt) h
      simp [h]
    · simp
  intro t u h
  have e := congrFun h j
  rw [evolve,evolve,lead,lead,add_right_inj] at e
  exact neg_injective (Real.exp_injective (mul_right_cancel₀ ne e))

theorem traceFreedom {n L : ℕ} {f : Bank} (free : Free n L f) (b : ℝ)
    {u : Bank} (hu : bounded u) :
    ∃ a : Bank, bounded a ∧ (∀ j ≥ L, a j = u j) ∧
      ∀ t : ℝ, ∀ m ≤ n, moment (evolve b a t) m =
        target b m + exp ((x (m+1)-1)*t) * (f m - target b m) := by
  obtain ⟨a,ha,r,w⟩ := free u hu
  exact ⟨a,ha,w,fun t m hm => by rw [response m ha,r m hm]⟩

theorem silent (n : ℕ) {u : Bank} (hu : bounded u) (nonzero : ∃ j ≥ n+1, u j ≠ 0) :
    ∃ a : Bank, bounded a ∧ (∀ j ≥ n+1, a j = u j) ∧
      Function.Injective (evolve 0 a) ∧
      ∀ t : ℝ, ∀ m ≤ n, moment (evolve 0 a t) m = 0 := by
  obtain ⟨a,ha,w,r⟩ := traceFreedom (freeZero n) 0 hu
  obtain ⟨j,hj,ne⟩ := nonzero
  refine ⟨a,ha,w,neverRepeats ⟨j,by rw [w j hj]; exact ne⟩,?_⟩
  intro t m hm
  simpa [target] using r t m hm

end DeepThought.MomentTrace
