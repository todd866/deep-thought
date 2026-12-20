import MomentDuplex
noncomputable section
namespace DeepThought.MomentCascade
open AlignedTail EchoMoments MomentWidth MomentRoute Real Finset Filter Topology

def series (b : ℝ) (a : Bank) (n : ℕ) (t : ℝ) :=
  ∑ i ∈ range (n+1), t^i / i.factorial * (a (n-i) - b)

def evolve (b : ℝ) (a : Bank) (t : ℝ) (n : ℕ) :=
  b + exp (-t) * series b a n t

def prev (b : ℝ) (a : Bank) : Bank
  | 0 => b
  | n+1 => a n

def Solution (b : ℝ) (u : ℝ → Bank) :=
  ∀ n t, HasDerivAt (fun s => u s n) (prev b (u t) n - u t n) t

theorem initial (b : ℝ) (a : Bank) : evolve b a 0 = a := by
  funext n
  simp [evolve,series,Finset.sum_range_succ']

theorem derivative (b : ℝ) (a : Bank) (n : ℕ) (t : ℝ) :
    HasDerivAt (series b a (n+1)) (series b a n t) t := by
  let f (i : ℕ) (s : ℝ) := s^(i+1) / (i+1).factorial * (a (n-i)-b)
  have d (i : ℕ) : HasDerivAt (f i) (t^i / i.factorial * (a (n-i)-b)) t := by
    unfold f
    have h := (((hasDerivAt_pow (i+1) t).div_const ((i+1).factorial:ℝ)).mul_const (a (n-i)-b))
    convert h using 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have h := (HasDerivAt.sum (u:=range (n+1)) (fun i _ => d i)).add_const (a (n+1)-b)
  have e : series b a (n+1) = fun s => (∑ i ∈ range (n+1), f i) s + (a (n+1)-b) := by
    funext s
    rw [series,Finset.sum_range_succ']
    simp [f,Finset.sum_apply]
  rw [e]
  exact h

theorem solves (b : ℝ) (a : Bank) : Solution b (evolve b a) := by
  intro n t
  have h := ((hasDerivAt_id' t).neg).exp
  cases n with
  | zero =>
    simpa [prev,evolve,series] using (h.mul_const (a 0-b)).const_add b
  | succ n =>
    convert (h.mul (derivative b a n t)).const_add b using 1
    · rfl
    change (b + exp (-t)*series b a n t) - (b + exp (-t)*series b a (n+1) t) = exp (-t)*(-1)*series b a (n+1) t + exp (-t)*series b a n t
    ring

theorem unique (b : ℝ) {u v : ℝ → Bank} (hu : Solution b u) (hv : Solution b v)
    {s : ℝ} (same : u s = v s) (t : ℝ) : u t = v t := by
  suffices ∀ n t, u t n = v t n from funext (fun n => this n t)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have d (r : ℝ) : HasDerivAt (fun x => exp x * (u x n-v x n)) 0 r := by
      have e : prev b (u r) n = prev b (v r) n := by
        cases n with
        | zero => rfl
        | succ m => exact ih m (by omega) r
      convert (hasDerivAt_exp r).mul ((hu n r).sub (hv n r)) using 1
      rw [e,Pi.sub_apply]; ring
    intro r
    have eq := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
      (fun x => (d x).deriv) r s
    simpa [same,exp_ne_zero,sub_eq_zero] using eq

theorem groupLaw (b : ℝ) (a : Bank) (s t : ℝ) :
    evolve b (evolve b a s) t = evolve b a (s+t) := by
  have d : Solution b (fun u => evolve b a (s+u)) := by
    intro n u
    simpa [Function.comp_def] using ((solves b a n (s+u)).comp u ((hasDerivAt_id' u).const_add s))
  exact unique b (solves b _) d (s:=0) (by simp [initial]) t

theorem reset (b : ℝ) (a : Bank) (t : ℝ) : evolve b (evolve b a t) (-t) = a := by
  rw [groupLaw,add_neg_cancel,initial]

theorem settles (b : ℝ) (a : Bank) (n : ℕ) :
    Tendsto (fun t => evolve b a t n) atTop (𝓝 b) := by
  have h := tendsto_finsetSum (f:=fun i (t : ℝ) =>
    exp (-t)*(t^i / i.factorial * (a (n-i)-b))) (a:=fun _ => (0:ℝ)) (range (n+1))
    (fun i _ => by
      have u := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero i).div_const
        (i.factorial:ℝ)).mul_const (a (n-i)-b)
      simp only [zero_div,zero_mul] at u
      exact u.congr (by intro t; ring))
  simpa [evolve,series,Finset.mul_sum] using h.const_add b

theorem controlled {b : ℝ} {a : Bank} (hb : |b| ≤ 1) (ha : bounded a)
    {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : |evolve b a t n - b| ≤ 2 := by
  have h : |series b a n t| ≤ exp t * 2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_le_exp_of_nonneg ht (n+1)) (by norm_num : (0:ℝ) ≤ 2))
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro i _
    have p : 0 ≤ t^i / i.factorial := by positivity
    rw [abs_mul,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [ha (n-i)])) p
  rw [evolve,add_sub_cancel_left,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq
    (by rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul])

theorem collective {b : ℝ} {a : Bank} (hb : |b| ≤ 1) (ha : bounded a) :
    Tendsto (fun t => moment (evolve b a t) 0) atTop (𝓝 (25/24*b)) := by
  have g : HasSum x (25/24) := by
    rw [show (25/24:ℝ) = (1-1/25)⁻¹ by norm_num]
    exact
      (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/25) (by norm_num))
  have h : Tendsto (fun t => ∑' j, x j * evolve b a t j) atTop (𝓝 (∑' j, x j*b)) := by
    apply tendsto_tsum_of_dominated_convergence (g.summable.mul_right 3)
    · intro j; exact (settles b a j).const_mul _
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht j
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (positive _)]
    apply mul_le_mul_of_nonneg_left _ (positive _).le
    have u := abs_le.mp (controlled hb ha ht j)
    have v := abs_le.mp hb
    rw [abs_le]; constructor <;> linarith
  rw [(g.mul_right b).tsum_eq] at h
  have e (j : ℕ) : w j ^ 2 = x j := by
    unfold w x; rw [← pow_mul,mul_comm j 2,pow_mul]; norm_num
  simpa only [moment,e,zero_add,pow_one] using h

theorem farEnd (b c t : ℝ) :
    Tendsto (evolve b (fun _ => c) t) atTop (𝓝 c) := by
  have h : HasSum (fun i : ℕ => t^i / i.factorial) (exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have q := ((h.mul_right (c-b)).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)).const_mul (exp (-t))
  have e : b + exp (-t)*(exp t*(c-b)) = c := by
    rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero]; ring
  have u := q.const_add b
  rw [e] at u
  exact u

theorem opposite (t : ℝ) :
    ∀ᶠ n in atTop, evolve 1 (fun _ => -1) t n < 0 :=
  (farEnd 1 (-1) t).eventually (gt_mem_nhds (by norm_num))

theorem apparentAgreement {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop,
      |moment (evolve 1 (fun _ => -1) t) 0 - 25/24| < ε ∧
      (∀ᶠ n in atTop, evolve 1 (fun _ => -1) t n < 0) ∧
      evolve 1 (evolve 1 (fun _ => -1) t) (-t) = (fun _ => -1) := by
  have h := collective (b:=1) (a:=fun _ => -1) (by norm_num) (by intro; norm_num)
  rw [mul_one] at h
  filter_upwards [Metric.tendsto_nhds.mp h ε he] with t ht
  exact ⟨by simpa [Real.dist_eq] using ht,opposite t,reset _ _ _⟩

end DeepThought.MomentCascade
