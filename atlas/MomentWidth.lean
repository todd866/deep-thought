import EchoMoments
noncomputable section
namespace DeepThought.MomentWidth
open AlignedTail EchoMoments Finset Filter Topology

def x (j : ℕ) : ℝ := (1/25:ℝ)^j
def poly : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, t => poly n t * (x n - t)

def elim : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, m => f m
  | n+1, f, m => x n * elim n f m - elim n f (m+1)

theorem positive (j : ℕ) : 0 < x j := by unfold x; positivity

theorem zeroAt (n j : ℕ) (h : j < n) : poly n (x j) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [poly]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · simp [e]
    · simp [ih e]

theorem sign (n j : ℕ) : 0 ≤ poly n (x j) := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    by_cases h : j < n+1
    · rw [zeroAt _ _ h]
    rw [poly]
    exact mul_nonneg ih (sub_nonneg.mpr (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/25)
      (by norm_num) (by omega : n ≤ j)))

theorem scale (n : ℕ) (t : ℝ) :
    poly (n+1) (t/25) = (1-t/25) * x n * poly n t := by
  induction n with
  | zero => simp [poly,x]
  | succ n ih =>
    rw [poly,ih,poly,show x (n+1) = x n / 25 by unfold x; rw [pow_succ]; ring]
    ring

theorem increment (n j : ℕ) :
    poly (n+1) (x (j+1)) - poly (n+1) (x j) =
      (1-x (n+1)) * (x j * poly n (x j)) := by
  have step (k : ℕ) : x (k+1) = x k / 25 := by unfold x; rw [pow_succ]; ring
  rw [step j,scale,poly,step n]
  ring

theorem mass (n : ℕ) : HasSum (fun j => x j * poly n (x j))
    (poly (n+1) 0 / (1-x (n+1))) := by
  have less : x (n+1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have z : Tendsto x atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have cont (m : ℕ) : Continuous (poly m) := by
    induction m with
    | zero => exact continuous_const
    | succ m ih => exact ih.mul (continuous_const.sub continuous_id)
  have h : Tendsto (fun k => ∑ j ∈ range k, x j * poly n (x j)) atTop
      (𝓝 (poly (n+1) 0 / (1-x (n+1)))) := by
    apply (((cont (n+1)).continuousAt.tendsto.comp z).div_const (1-x (n+1))).congr'
    filter_upwards with k
    simp only [Function.comp_apply]
    rw [div_eq_iff (sub_ne_zero.mpr less.ne'),mul_comm,mul_sum]
    simp_rw [← increment]
    rw [sum_range_sub (fun i => poly (n+1) (x i)),zeroAt (n+1) 0 (by omega),sub_zero]
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun j => mul_nonneg (positive j).le (sign n j)) _).mpr h

theorem reduce {c : ℕ → ℝ} (hc : bounded c) (n m : ℕ) :
    HasSum (fun j => x j ^ (m+1) * poly n (x j) * c j) (elim n (moment c) m) := by
  induction n generalizing m with
  | zero =>
    have s : Summable (fun j => x j ^ (m+1) * c j) := by
      apply Summable.of_norm
      apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/25)
        (by norm_num)).of_nonneg_of_le (fun j => norm_nonneg _)
      intro j
      have p := positive j
      have u : x j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < x j ^ (m+1))]
      exact (mul_le_of_le_one_right (by positivity) (hc j)).trans
        (pow_le_of_le_one p.le u (by omega))
    have e (j : ℕ) : w j ^ 2 = x j := by
      unfold w x
      rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
    simpa only [elim,moment,e,poly,mul_one] using s.hasSum
  | succ n ih =>
    rw [elim]
    convert ((ih m).mul_left (x n)).sub (ih (m+1)) using 1
    funext j
    rw [poly,pow_succ _ (m+1)]
    ring

theorem width {c : ℕ → ℝ} (hc : bounded c) (n : ℕ) :
    |elim n (moment c) 0| ≤ poly (n+1) 0 / (1-x (n+1)) := by
  rw [← Real.norm_eq_abs]
  apply (reduce hc n 0).norm_le_of_bounded (mass n)
  intro j
  rw [Real.norm_eq_abs,abs_mul,pow_one,abs_of_nonneg (mul_nonneg (positive j).le (sign n j))]
  exact mul_le_of_le_one_right (mul_nonneg (positive j).le (sign n j)) (hc j)

theorem attained (n : ℕ) : elim n (moment (fun _ => 1)) 0 =
    poly (n+1) 0 / (1-x (n+1)) := by
  have e := reduce (c:=fun _ => 1) (by intro j; norm_num) n 0
  simp only [zero_add,pow_one,mul_one] at e
  exact e.unique (mass n)

theorem alternating (n m : ℕ) (r : ℝ) (f : ℕ → ℝ)
    (h : ∀ i, m ≤ i → i ≤ m+n → f i = (-1:ℝ)^i*r) :
    elim n f m = poly n (-1) * ((-1:ℝ)^m*r) := by
  induction n generalizing m with
  | zero => simp [elim,poly,h m (by omega) (by omega)]
  | succ n ih =>
    rw [elim,ih m (by intros; apply h <;> omega),ih (m+1) (by intros; apply h <;> omega),
      poly,pow_succ]
    ring

theorem product (n : ℕ) (t : ℝ) : poly n t = ∏ j ∈ range n, (x j-t) := by
  induction n with
  | zero => simp [poly]
  | succ n ih => rw [poly,ih,prod_range_succ]

theorem constantTerm (n : ℕ) : poly n 0 = x (∑ i ∈ range n, i) := by
  induction n with
  | zero => simp [poly,x]
  | succ n ih => rw [poly,ih,sum_range_succ,sub_zero]; exact (pow_add _ _ _).symm

def radius (n : ℕ) := x (∑ i ∈ range (n+1), i) /
  (1-x (n+1)) / (∏ j ∈ range n, (1+x j))

theorem upper (n : ℕ) (r : ℝ) {c : ℕ → ℝ} (hc : bounded c)
    (h : ∀ j ≤ n, moment c j = (-1:ℝ)^j*r) : r ≤ radius n := by
  have e := (le_abs_self _).trans (width hc n)
  rw [alternating n 0 r _ (by intro i _ hi; apply h; omega),pow_zero,one_mul,
    constantTerm,product] at e
  unfold radius
  have posP : 0 < ∏ i ∈ range n, (1+x i) :=
    prod_pos (fun i _ => add_pos one_pos (positive i))
  rw [le_div_iff₀ posP,mul_comm]
  simpa only [sub_neg_eq_add,add_comm (x _) 1] using e

end DeepThought.MomentWidth
