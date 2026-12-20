import AlignedTail
noncomputable section
namespace DeepThought.EchoBudget
open AlignedTail Real Finset Filter Topology

def idx (n : ℕ) := n.unpair.1
def echo (n : ℕ) := probe (n+1) + probe (idx n)

theorem gap (n : ℕ) : 3 * probe (n+1) ≤ echo (n+1) - echo n := by
  have hi : idx n ≤ n := by simpa [idx] using Nat.left_le_pair n.unpair.1 n.unpair.2
  have mono : probe (idx n) ≤ probe (n+1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have next : probe (n+1+1) = 5 * probe (n+1) := by unfold probe; rw [pow_succ]; ring
  have p : 0 ≤ probe (idx (n+1)) := by unfold probe; positivity
  unfold echo
  linarith

theorem shift (j m : ℕ) (h : j < m) (t : ℝ) :
    sin (w j * (probe m + t)) = sin (w j * t) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ m from h)
  rw [mul_add,add_comm,show w j * probe (j+1+k) = ((5^k:ℕ):ℝ)*(2*π) by
    unfold w probe; rw [pow_add,pow_succ,div_pow,one_pow]; push_cast; field_simp,
    sin_add_nat_mul_two_pi]

theorem cut {c : ℕ → ℝ} (hc : bounded c) (N : ℕ) (t : ℝ) :
    |record 0 c t - ∑ j ∈ range N, wave 0 c t j| ≤ 5*w N/4 := by
  let b (i : ℕ) := c (i+N)
  have hb : bounded b := fun i => hc _
  have eq : splice N c b = c := by
    funext i; unfold splice b; split
    · rfl
    · rw [Nat.sub_add_cancel (by omega)]
  have e := splitTrace N hc hb t
  rw [eq] at e
  rw [e,add_sub_cancel_left]
  simpa using (envelope N t 1 (by norm_num) hb).2

theorem near {c : ℕ → ℝ} (hc : bounded c) (n : ℕ) :
    |record 0 c (echo n) - record 0 c (probe (idx n))| ≤ 5*w (n+1)/2 := by
  have p := cut hc (n+1) (echo n)
  have e : ∑ j ∈ range (n+1), wave 0 c (echo n) j =
      ∑ j ∈ range (n+1), wave 0 c (probe (idx n)) j := by
    apply sum_congr rfl
    intro j hj
    simp only [wave,echo,zero_add,shift j (n+1) (mem_range.mp hj)]
  rw [e] at p
  have q := cut hc (n+1) (probe (idx n))
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp p).1,(abs_le.mp p).2,
    (abs_le.mp q).1,(abs_le.mp q).2])

theorem revisit {c : ℕ → ℝ} (hc : bounded c) (k : ℕ) :
    Tendsto (fun m => record 0 c (echo (Nat.pair k m))) atTop (𝓝 (record 0 c (probe k))) := by
  have ht : Tendsto (fun m => Nat.pair k m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => (Nat.right_le_pair k m).trans (Nat.le_succ _)) tendsto_id
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/5)
    (by norm_num : (1:ℝ)/5 < 1)).comp ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun m => by
    simpa [idx,Real.norm_eq_abs] using near hc (Nat.pair k m) :
    ∀ m, ‖record 0 c (echo (Nat.pair k m)) - record 0 c (probe k)‖ ≤ 5*w (Nat.pair k m+1)/2)
  simpa [w,Function.comp_def] using (hz.const_mul 5).div_const 2

theorem unique {c b y : ℕ → ℝ} (hc : bounded c) (hb : bounded b)
    (p : Summable (fun n => (record 0 c (echo n) - y n)^2))
    (q : Summable (fun n => (record 0 b (echo n) - y n)^2)) : c = b := by
  apply exactRead 0 hc hb
  intro k
  rw [zero_add]
  have ht : Tendsto (Nat.pair k) atTop atTop :=
    tendsto_atTop_mono (Nat.right_le_pair k) tendsto_id
  have hz := ((p.tendsto_atTop_zero.add q.tendsto_atTop_zero).const_mul (2:ℝ)).comp ht
  have h : Tendsto (fun m => (record 0 c (echo (Nat.pair k m)) -
      record 0 b (echo (Nat.pair k m)))^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _) _ (by simpa [Function.comp_def] using hz :
      Tendsto (fun m => 2*((record 0 c (echo (Nat.pair k m))-y (Nat.pair k m))^2 +
        (record 0 b (echo (Nat.pair k m))-y (Nat.pair k m))^2)) atTop (𝓝 0))
    intro m
    nlinarith [sq_nonneg (record 0 c (echo (Nat.pair k m)) + record 0 b (echo (Nat.pair k m)) -
      2*y (Nat.pair k m))]
  have e := tendsto_nhds_unique (((revisit hc k).sub (revisit hb k)).pow 2) h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp e)

theorem sparseBound (N : ℕ) {c : ℕ → ℝ} (hc : bounded c) (k : ℕ) :
    (record N c (probe k))^2 ≤ (25/16*w N)*w k := by
  have u : |record N c (probe k)| ≤ 5*w N/4 := by
    simpa using (envelope N (probe k) 1 (by norm_num) hc).2
  have v : |record N c (probe k)| ≤ 5*w k/4 := by
    let z := splice N (fun _ => 0) c
    have hz : bounded z := by
      intro j; unfold z splice; split
      · norm_num
      · exact hc _
    have e := splitTrace N (p:=fun _ => 0) (by intro i; norm_num) hc (probe k)
    have first : ∑ j ∈ range N, wave 0 (fun _ => 0) (probe k) j = 0 := by simp [wave]
    rw [first,zero_add] at e
    have tail := cut hz k (probe k)
    have q : ∑ j ∈ range k, wave 0 z (probe k) j = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [wave,quiet j k (mem_range.mp hj)]
    rw [q,sub_zero] at tail
    rw [← e]
    exact tail
  have b := mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)
  rw [← sq,sq_abs] at b
  linarith

theorem sparse {B : ℝ} (hp : 0 < B) (p : ℕ → ℝ) (h : bounded p) :
    ∃ N : ℕ, ∃ y : ℕ → ℝ, ∀ c, bounded c →
      let err := fun k => (record 0 (splice N p c) (probe k) - y k)^2
      Summable err ∧ ∑' k, err k < B := by
  obtain ⟨N,hn⟩ := exists_pow_lt_of_lt_one (y:=(1/5:ℝ)) (by positivity : 0 < B*64/125) (by norm_num)
  refine ⟨N,fun k => ∑ j ∈ range N, wave 0 p (probe k) j,?_⟩
  intro c hc
  simp only [splitTrace N h hc, add_sub_cancel_left]
  have g : HasSum (fun k => 25/16*w N * w k) (125/64*w N) := by
    convert (geo 0).mul_left (25/16*w N) using 1
    · simp
    · simp [w]; ring
  have s := g.summable.of_nonneg_of_le (fun _ => sq_nonneg _) (sparseBound N hc)
  refine ⟨s, lt_of_le_of_lt (s.tsum_le_tsum (sparseBound N hc) g.summable) ?_⟩
  rw [g.tsum_eq]
  unfold w
  linarith

theorem relative : Tendsto (fun n => echo n / probe (n+1)) atTop (𝓝 1) := by
  have hi (n : ℕ) : 2*idx n ≤ n+1 := by
    have aux (k m : ℕ) : 2*k ≤ Nat.pair k m + 1 := by
      unfold Nat.pair
      split <;> nlinarith
    simpa [idx] using aux n.unpair.1 n.unpair.2
  have ht : Tendsto (fun n => n+1-idx n) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    have := hi n
    omega
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/5)
    (by norm_num : (1:ℝ)/5 < 1)).comp ht
  have e (n : ℕ) : echo n / probe (n+1) = 1 + (1/5:ℝ)^(n+1-idx n) := by
    have := hi n
    have p : (5:ℝ)^(n+1) = 5^(idx n)*5^(n+1-idx n) := by
      rw [← pow_add,show idx n+(n+1-idx n)=n+1 by omega]
    unfold echo probe
    rw [p,div_pow,one_pow]
    field_simp
  simp_rw [e]
  simpa [Function.comp_def] using hz.const_add 1

end DeepThought.EchoBudget
