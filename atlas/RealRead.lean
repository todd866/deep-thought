import SparseEar

namespace DeepThought.RealRead
open Complex DeepThought.SparseEar
noncomputable section

def bend (x : ℕ → ℂ) (k : ℕ) :=
  hear x (4^k) - 2*hear x (4^k/2) + hear x 0

theorem halfSilent (k j : ℕ) (lt : j < k) : tone (4^k/2) j = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k from lt)
  rw [tone,exp_eq_one_iff]
  refine ⟨4^m,?_⟩
  rw [pow_add,pow_succ]
  push_cast
  field_simp
  ring

theorem halfTurn (k : ℕ) : tone (4^k/2) k = I := by
  rw [tone,show Real.pi * (4^k/2) / 4^k = Real.pi/2 by field_simp]
  push_cast
  rw [exp_pi_div_two_mul_I]

theorem doubled (k j : ℕ) : tone (4^k) j = tone (4^k/2) j ^ 2 := by
  rw [tone,tone,sq,← exp_add]
  congr 1
  push_cast
  ring

theorem second (x : ℕ → ℂ) (hx : Summable x) (k : ℕ) :
    HasSum (fun j => x j * (tone (4^k/2) j - 1)^2) (bend x k) := by
  have h := ((audible x hx (4^k)).hasSum.sub
    ((audible x hx (4^k/2)).hasSum.mul_left 2)).add (audible x hx 0).hasSum
  unfold bend hear
  convert h using 1
  funext j
  rw [doubled,show tone 0 j = 1 by simp [tone]]
  ring

theorem small (k j : ℕ) :
    ‖tone (4^k/2) (j+(k+1)) - 1‖^2 ≤ (Real.pi/8)^2 * (1/16:ℝ)^j := by
  have h : ‖tone (4^k/2) (j+(k+1)) - 1‖ ≤ (Real.pi/8)*(1/4:ℝ)^j := by
    apply (chord _).trans
    rw [abs_of_pos (by positivity),pow_add,pow_succ,div_pow,one_pow]
    exact le_of_eq (by field_simp; norm_num)
  have a := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,show (1/4:ℝ)^2 = 1/16 by norm_num] at a
  exact a

theorem leakage (x : ℕ → ℂ) (hx : Summable x) (k : ℕ)
    (M : ℝ) (bound : ∀ j, ‖x j‖ ≤ M) :
    ‖bend x k + 2*I*x k‖ ≤ Real.pi^2/60*M := by
  let f := fun j => x j * (tone (4^k/2) j - 1)^2
  have h : HasSum f (bend x k) := second x hx k
  have ht := (summable_nat_add_iff (f:=f) (k+1)).mpr h.summable
  have p : (∑ j ∈ Finset.range (k+1), f j) = -2*I*x k := by
    rw [Finset.sum_range_succ,Finset.sum_eq_zero]
    · simp [f,halfTurn]
      linear_combination x k * I_sq
    · intro j hj
      simp [f,halfSilent k j (Finset.mem_range.mp hj)]
  have q := (ht.hasSum.sum_range_add).unique h
  rw [p] at q
  have r : HasSum (fun j => f (j+(k+1))) (bend x k + 2*I*x k) := by
    rw [← q]
    convert ht.hasSum using 1
    ring
  have g := (hasSum_geometric_of_lt_one (r:=(1/16:ℝ)) (by norm_num) (by norm_num)).mul_left
    (M*(Real.pi/8)^2)
  rw [show Real.pi^2/60*M = M*(Real.pi/8)^2*(1-1/16)⁻¹ by ring]
  apply r.norm_le_of_bounded g
  intro j
  unfold f
  rw [norm_mul,norm_pow,mul_assoc]
  exact mul_le_mul (bound _) (small k j) (sq_nonneg _) ((norm_nonneg _).trans (bound 0))

theorem localBound (x : ℕ → ℂ) (hx : Summable x) (k : ℕ)
    (M : ℝ) (bound : ∀ j, ‖x j‖ ≤ M) :
    ‖x k‖ ≤ (|(changeAt x k).re| + |(bend x k).re|)/2 + 4/5*M := by
  have mn := (norm_nonneg _).trans (bound 0)
  have a := (abs_re_le_norm _).trans (remainder x hx k M bound)
  have b := (abs_re_le_norm _).trans (leakage x hx k M bound)
  simp [mul_re] at a b
  have p := mul_le_mul_of_nonneg_right Real.pi_lt_four.le mn
  have q := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 2) mn
  have re : |(x k).re| ≤ |(changeAt x k).re|/2 + 2/3*M := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,
      le_abs_self (changeAt x k).re,neg_le_abs (changeAt x k).re]
  have im : |(x k).im| ≤ |(bend x k).re|/2 + 2/15*M := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp b).1,(abs_le.mp b).2,
      le_abs_self (bend x k).re,neg_le_abs (bend x k).re]
  linarith [norm_le_abs_re_add_abs_im (x k)]

theorem stable (x : ℕ → ℂ) (hx : Summable x) (E B : ℝ) (observed : ℕ → Prop)
    (data : ∀ k, observed k → |(changeAt x k).re| + |(bend x k).re| ≤ E)
    (tail : ∀ k, ¬ observed k → ‖x k‖ ≤ B) (j : ℕ) :
    ‖x j‖ ≤ max B (5*E/2) := by
  let S := Set.range (fun k => ‖x k‖)
  let M := sSup S
  have hb : BddAbove S := by
    refine ⟨∑' k, ‖x k‖, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact hx.norm.le_tsum k (fun _ _ => norm_nonneg _)
  have bound (k : ℕ) : ‖x k‖ ≤ M := le_csSup hb ⟨k,rfl⟩
  have h : M ≤ max B (E/2+4/5*M) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k,rfl⟩
    by_cases seen : observed k
    · apply le_max_of_le_right
      linarith [data k seen,localBound x hx k M bound]
    · exact le_max_of_le_left (tail k seen)
  apply (bound j).trans
  rcases le_max_iff.mp h with a|a
  · exact le_max_of_le_left a
  · apply le_max_of_le_right
    linarith

theorem recover (x y : ℕ → ℂ) (hx : Summable x) (hy : Summable y) (bias : ℝ)
    (start : (hear x 0).re - (hear y 0).re = bias)
    (whole : ∀ k : ℕ, (hear x (4^k)).re - (hear y (4^k)).re = bias)
    (half : ∀ k : ℕ, (hear x (4^k/2)).re - (hear y (4^k/2)).re = bias) :
    x = y := by
  have h (k : ℕ) (_ : True) :
      |(changeAt (x-y) k).re| + |(bend (x-y) k).re| ≤ 0 := by
    simp [changeAt,bend,subtract _ _ hx hy,whole,half,start]
    ring_nf
  funext j
  have a := stable (x-y) (hx.sub hy) 0 0 (fun _ => True) h (by simp) j
  simpa [sub_eq_zero] using a

open Filter Topology

theorem baseline (x : ℕ → ℂ) (hx : Summable x) :
    Tendsto (fun k : ℕ => hear x (4^k)) atTop (𝓝 (hear x 0)) := by
  apply tendsto_tsum_of_dominated_convergence
    (f:=fun k : ℕ => fun j => x j * tone (4^k) j)
    (g:=fun j => x j * tone 0 j) hx.norm
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with k hk
    simp [silent k j hk,show tone 0 j = 1 by simp [tone]]
  · exact Eventually.of_forall (fun k j => by
      simp only [norm_mul,tone,norm_exp_ofReal_mul_I,mul_one,le_refl])

def reading (x : ℕ → ℂ) (b : ℝ) (k : ℕ) := (hear x (2^k/2)).re + b

theorem doubling (x y : ℕ → ℂ) (hx : Summable x) (hy : Summable y)
    (a b : ℝ) (h : reading x a = reading y b) : x = y ∧ a = b := by
  have whole (k : ℕ) : (hear x (4^k)).re - (hear y (4^k)).re = b-a := by
    have e := congrFun h (2*k+1)
    unfold reading at e
    rw [pow_succ,pow_mul,show (2:ℝ)^2 = 4 by norm_num, mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
    linarith
  have half (k : ℕ) : (hear x (4^k/2)).re - (hear y (4^k/2)).re = b-a := by
    have e := congrFun h (2*k)
    unfold reading at e
    rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num] at e
    linarith
  have start : (hear x 0).re - (hear y 0).re = b-a := by
    have limit := (continuous_re.continuousAt.tendsto.comp (baseline x hx)).sub
      (continuous_re.continuousAt.tendsto.comp (baseline y hy))
    exact tendsto_nhds_unique limit (tendsto_const_nhds.congr'
      (Eventually.of_forall fun k => (whole k).symm))
  have eq := recover x y hx hy (b-a) start whole half
  rw [eq] at start
  exact ⟨eq,by linarith⟩

end
end DeepThought.RealRead
