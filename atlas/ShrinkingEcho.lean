import EchoBudget
noncomputable section
namespace DeepThought.ShrinkingEcho
open Real Finset Filter Topology AlignedTail EchoBudget

def tone (c : ℕ → ℝ) (j : ℕ) (z : ℂ) :=
  (w j : ℂ) * c j * Complex.sin (w j * z)
def whole (c : ℕ → ℝ) (z : ℂ) := ∑' j, tone c j z

theorem restrict (c : ℕ → ℝ) (t : ℝ) : whole c t = (record 0 c t : ℂ) := by
  simp [whole,record,Complex.ofReal_tsum,wave,tone,Complex.ofReal_sin]

theorem sinBound (z : ℂ) : ‖Complex.sin z‖ ≤ exp ‖z‖ := by
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,show ‖(2:ℂ)‖ = 2 by norm_num]
  have e := (norm_sub_le _ _).trans (add_le_add
    (Complex.norm_exp_le_exp_norm (-z * Complex.I)) (Complex.norm_exp_le_exp_norm (z * Complex.I)))
  simp only [norm_mul,norm_neg,Complex.norm_I,mul_one] at e
  linarith

theorem entire {c : ℕ → ℝ} (hc : bounded c) : Differentiable ℂ (whole c) := by
  intro z
  let R := ‖z‖+1
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [Metric.mem_ball,R]
  apply DifferentiableOn.differentiableAt _ (Metric.isOpen_ball.mem_nhds hz)
  have g : Summable (fun j => w j * exp R) := by
    simpa using ((geo 0).mul_right (exp R)).summable
  apply Complex.differentiableOn_tsum_of_summable_norm (F:=tone c) g _ Metric.isOpen_ball
  · intro i x hx
    have px : ‖x‖ < R := by simpa [Metric.mem_ball] using hx
    have small : w i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have e : ‖(w i : ℂ)*x‖ ≤ R := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) small).trans px.le
    unfold tone
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (pos _)]
    exact mul_le_mul (mul_le_of_le_one_right (pos i).le (hc i))
      ((sinBound _).trans (exp_le_exp.mpr e)) (norm_nonneg _) (pos i).le
  · intro i; unfold tone; fun_prop

theorem order {c b : ℕ → ℝ} (hc : bounded c) (hb : bounded b) (ne : c ≠ b) :
    ∃ k : ℕ, ∃ a : ℝ, 0 < a ∧ ∀ᶠ t : ℝ in 𝓝 0,
      |t|^k * a ≤ |record 0 c t - record 0 b t| := by
  let F := whole c - whole b
  have hf : Differentiable ℂ F := (entire hc).sub (entire hb)
  have nz : ¬∀ᶠ z in 𝓝 (0:ℂ), F z = 0 := by
    intro h
    have ha : AnalyticOnNhd ℂ F Set.univ := fun z _ => hf.analyticAt z
    have same := ha.eqOn_of_preconnected_of_eventuallyEq
      (g:=fun _ => 0) (fun _ _ => analyticAt_const) isPreconnected_univ (Set.mem_univ 0) h
    apply ne
    apply exactRead 0 hc hb
    intro k
    have e := same (Set.mem_univ ((probe (0+k) : ℝ) : ℂ))
    simpa [F,restrict,sub_eq_zero] using e
  obtain ⟨k,g,hg,h0,p⟩ :=
    (hf.analyticAt 0).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr nz
  have hpos := norm_pos_iff.mpr h0
  refine ⟨k,‖g 0‖/2,half_pos hpos,?_⟩
  have u : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ))
  filter_upwards [u.eventually p, (hg.continuousAt.norm.tendsto.comp u).eventually
    (lt_mem_nhds (half_lt_self hpos))] with t ht hgt
  have eq := congrArg norm ht
  simp only [F,Pi.sub_apply,restrict,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    smul_eq_mul,norm_mul,norm_pow,sub_zero] at eq
  rw [eq]
  exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (by positivity)

def slow (n : ℕ) := 1 / Real.log ((n:ℝ)+2)

theorem shrinks : Tendsto slow atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  unfold slow
  simpa [Pi.inv_def,one_div,Function.comp_def] using (Real.tendsto_log_atTop.comp h).inv_tendsto_atTop

theorem persistent (k : ℕ) : ¬ Summable (fun n => (|slow n|^k)^2) := by
  intro s
  have hn : Summable (fun n : ℕ => 1/((n:ℝ)+2)) := by
    apply Summable.of_norm_bounded_eventually (s.mul_left ((k*2).factorial:ℝ))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards with n
    have hn : 1 < (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hp := Real.log_pos hn
    have he := Real.pow_div_factorial_le_exp _ hp.le (k*2)
    rw [Real.exp_log (by linarith)] at he
    rw [Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/((n:ℝ)+2))]
    unfold slow
    rw [abs_of_pos (by positivity : 0 < 1/Real.log ((n:ℝ)+2)),← pow_mul,div_pow,one_pow]
    field_simp at he ⊢
    linarith
  apply Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 2]
  simpa using hn

theorem approx {c : ℕ → ℝ} (hc : bounded c) (n : ℕ) (d : ℝ) :
    |record 0 c (probe n+d) - record 0 c d| ≤ 5*w n/2 := by
  have p := cut hc n (probe n+d)
  have e : ∑ j ∈ range n, wave 0 c (probe n+d) j = ∑ j ∈ range n, wave 0 c d j := by
    apply sum_congr rfl
    intro j hj
    simp only [wave,zero_add,shift j n (mem_range.mp hj)]
  rw [e] at p
  have q := cut hc n d
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp p).1,(abs_le.mp p).2,
    (abs_le.mp q).1,(abs_le.mp q).2])

def fitsData (δ y c : ℕ → ℝ) :=
  Summable (fun n => (record 0 c (probe n + δ n) - y n)^2)

theorem transfer {c δ y : ℕ → ℝ} (hc : bounded c) (h : fitsData δ y c) :
    Summable (fun n => (record 0 c (δ n) - y n)^2) := by
  have g : Summable (fun n => (5*w n/2)^2) := by
    have u := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (1/5:ℝ)^2)
      (by norm_num)).mul_left ((5/2:ℝ)^2)
    convert u using 1
    funext n
    rw [w,← pow_mul, Nat.mul_comm 2 n,pow_mul]
    ring
  apply ((g.add h).mul_left 2).of_nonneg_of_le (fun n => sq_nonneg _)
  intro n
  have b := sq_le_sq.mpr ((approx hc n (δ n)).trans (le_abs_self _))
  nlinarith [sq_nonneg (2*record 0 c (probe n+δ n)-record 0 c (δ n)-y n)]

theorem identify {c b δ y : ℕ → ℝ} (hc : bounded c) (hb : bounded b)
    (hd : Tendsto δ atTop (𝓝 0)) (inf : ∀ k : ℕ, ¬ Summable (fun n => (|δ n|^k)^2))
    (p : fitsData δ y c) (q : fitsData δ y b) : c = b := by
  by_contra ne
  obtain ⟨k,a,ha,h⟩ := order hc hb ne
  apply inf k
  apply Summable.of_norm_bounded_eventually
    (((transfer hc p).add (transfer hb q)).mul_left (2/a^2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hd.eventually h] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have e := pow_le_pow_left₀ (by positivity) hn 2
  rw [sq_abs,mul_pow] at e
  field_simp
  nlinarith [sq_nonneg (record 0 c (δ n)+record 0 b (δ n)-2*y n)]

theorem logarithmic {c b y : ℕ → ℝ} (hc : bounded c) (hb : bounded b)
    (p : fitsData slow y c) (q : fitsData slow y b) : c = b :=
  identify hc hb shrinks persistent p q

theorem tiny {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n ∧ δ n ≤ ε) ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ c b y, bounded c → bounded b → fitsData δ y c → fitsData δ y b → c = b := by
  let a := ε * Real.log 2
  have ha : 0 < a := mul_pos he (log_pos (by norm_num))
  have hz : Tendsto (fun n => a * slow n) atTop (𝓝 0) := by
    simpa using shrinks.const_mul a
  refine ⟨fun n => a * slow n,?_,hz,?_⟩
  · intro n
    have p := Real.log_pos (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (1:ℝ) < n+2)
    unfold slow
    refine ⟨by positivity,?_⟩
    change a * (1 / Real.log ((n:ℝ)+2)) ≤ ε
    rw [← mul_div_assoc,mul_one,div_le_iff₀ p]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by simp)) he.le
  · intro c b y hc hb
    apply identify hc hb hz
    intro k h
    apply persistent k
    have u := h.mul_left ((a^k)^2)⁻¹
    simpa only [abs_mul,abs_of_pos ha,mul_pow,inv_mul_cancel_left₀ (by positivity : (a^k)^2 ≠ 0)] using u

end DeepThought.ShrinkingEcho
