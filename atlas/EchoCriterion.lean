import ShrinkingEcho
noncomputable section
namespace DeepThought.EchoCriterion
open AlignedTail ShrinkingEcho Filter Topology Real

def delay (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => c j

def cancel (k : ℕ) (c : ℕ → ℝ) (j : ℕ) :=
  (delay c j - w (k+1)*c j)/2

theorem safe {c : ℕ → ℝ} (hc : bounded c) (k : ℕ) : bounded (cancel k c) := by
  intro j
  have a : |delay c j| ≤ 1 := by cases j with
    | zero => simp [delay]
    | succ i => exact hc i
  have b : |w (k+1)*c j| ≤ 1 := by
    rw [abs_mul,abs_of_pos (pos _)]
    exact (mul_le_of_le_one_right (pos _).le (hc j)).trans (pow_le_one₀ (by norm_num) (by norm_num))
  unfold cancel
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sub (delay c j) (w (k+1)*c j)]

theorem response {c : ℕ → ℝ} (hc : bounded c) (k : ℕ) (t : ℝ) :
    record 0 (cancel k c) t = (record 0 c (t/5) - w k * record 0 c t)/10 := by
  have hd : bounded (delay c) := by
    intro j
    cases j with
    | zero => simp [delay]
    | succ i => exact hc i
  have e : record 0 (delay c) t = record 0 c (t/5) / 5 := by
    unfold record
    rw [(envelope 0 t 1 (by norm_num) hd).1.tsum_eq_zero_add,
        show wave 0 (delay c) t 0 = 0 by simp [wave,delay],zero_add,
        ← tsum_div_const]
    apply tsum_congr
    intro j
    simp only [wave,delay,zero_add,w,pow_succ]
    ring_nf
  have u := (((envelope 0 t 1 (by norm_num) hd).1.hasSum.sub
    ((envelope 0 t 1 (by norm_num) hc).1.hasSum.mul_left (w (k+1)))).mul_left (1/2:ℝ)).tsum_eq
  calc
    _ = 1/2 * (record 0 (delay c) t - w (k+1)*record 0 c t) := by
      unfold record
      rw [← u]
      apply tsum_congr
      intro j
      simp only [wave,cancel]
      ring
    _ = _ := by rw [e,w,w,pow_succ]; ring

theorem flat (k : ℕ) : ∃ c, bounded c ∧ c 0 ≠ 0 ∧ (∀ j > k, c j = 0) ∧
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ t, record 0 c t = t^k*g t := by
  induction k with
  | zero =>
    refine ⟨fun j => if j = 0 then 1 else 0,?_,by simp,?_,sin,analyticAt_sin,?_⟩
    · intro j; dsimp; split <;> norm_num
    · intro j hj; simp [hj.ne']
    · intro t
      unfold record
      rw [tsum_eq_single 0]
      · simp [wave,w]
      · intro j hj; simp [wave,hj]
  | succ k ih =>
    obtain ⟨c,hc,h0,fin,g,hg,eq⟩ := ih
    let h := fun t : ℝ => g (t/5) - g t
    have ah : AnalyticAt ℝ h 0 := by
      have a : AnalyticAt ℝ (fun t : ℝ => t/5) 0 := by fun_prop
      have b : AnalyticAt ℝ g ((fun t : ℝ => t/5) 0) := by simpa using hg
      exact (b.fun_comp (f:=fun t : ℝ => t/5) a).sub hg
    refine ⟨cancel k c,safe hc k,?_,?_,fun t => (w k/10)*dslope h 0 t,
      analyticAt_const.mul (ah.dslope 0),?_⟩
    · simp [cancel,delay,(pos (k+1)).ne',h0]
    · rintro (_|j) hj
      · omega
      · simp [cancel,delay,fin j (by omega),fin (j+1) (by omega)]
    · intro t
      have q := sub_smul_dslope h 0 t
      rw [sub_zero,smul_eq_mul,show h 0 = 0 by simp [h],sub_zero] at q
      rw [response hc,eq,eq,pow_succ,show (t/5)^k = t^k*w k by
        rw [w,div_pow,div_pow,one_pow]; ring]
      change t * dslope h 0 t = g (t/5) - g t at q
      linear_combination -(t^k*w k/10)*q

theorem invisible {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) (k : ℕ)
    (hs : Summable (fun n => (|δ n|^k)^2)) :
    ∃ c, bounded c ∧ c 0 ≠ 0 ∧ (∀ j > k, c j = 0) ∧ fitsData δ 0 c := by
  obtain ⟨c,hc,h0,fin,g,hg,eq⟩ := flat k
  refine ⟨c,hc,h0,fin,?_⟩
  have close : ∀ᶠ n in atTop, |g (δ n)| < |g 0| + 1 :=
    (hg.continuousAt.abs.tendsto.comp hd).eventually (gt_mem_nhds (by linarith))
  apply Summable.of_norm_bounded_eventually (hs.mul_right ((|g 0| + 1)^2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [close,eventually_gt_atTop k] with n hn hnk
  have same : record 0 c (probe n + δ n) = record 0 c (δ n) := by
    apply tsum_congr
    intro j
    by_cases h : j < n
    · simp only [wave,zero_add,EchoBudget.shift j n h]
    · simp [wave,fin j (by omega)]
  rw [Pi.zero_apply,sub_zero,same,eq,Real.norm_eq_abs,abs_pow,abs_mul,abs_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hn.le 2) (sq_nonneg _)

def Identifies (δ : ℕ → ℝ) : Prop :=
  ∀ c b y, bounded c → bounded b → fitsData δ y c → fitsData δ y b → c = b

theorem criterion {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) :
    Identifies δ ↔ ∀ k : ℕ, ¬ Summable (fun n => (|δ n|^k)^2) := by
  constructor
  · intro idn k hs
    obtain ⟨c,hc,h0,_,fit⟩ := invisible hd k hs
    have z : fitsData δ 0 0 := by simp [fitsData,record,wave]
    have e := idn c 0 0 hc (by intro j; simp) fit z
    exact h0 (by rw [e]; rfl)
  · intro inf c b y hc hb
    exact identify hc hb hd inf

def powerDelay (p : ℝ) (n : ℕ) := 1 / ((n:ℝ)+2)^p

theorem powerFails {p : ℝ} (hp : 0 < p) : ¬ Identifies (powerDelay p) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have hd : Tendsto (powerDelay p) atTop (𝓝 0) := by
    unfold powerDelay
    simpa [Pi.inv_def,one_div,Function.comp_def] using
      ((tendsto_rpow_atTop hp).comp ht).inv_tendsto_atTop
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(2*p))
  rw [div_lt_iff₀ (by positivity : 0 < 2*p)] at hk
  intro h
  apply (criterion hd).mp h k
  have s := (Real.summable_one_div_nat_rpow (p:=p*((k*2:ℕ):ℝ))).mpr (by push_cast; nlinarith)
  have u := (summable_nat_add_iff 2).mpr s
  convert u using 1
  funext n
  unfold powerDelay
  rw [abs_of_pos (by positivity : 0 < 1/((n:ℝ)+2)^p),← pow_mul,div_pow,one_pow,
    ← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rfl

/-- Fixing an arbitrarily small positive budget does not remove the obstruction. -/
theorem smallBudget {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (fail : ¬Identifies δ) {B : ℝ} (hB : 0 < B) :
    ∃ c, bounded c ∧ c 0 ≠ 0 ∧ fitsData δ 0 c ∧
      (∑' n, (record 0 c (probe n + δ n))^2) < B := by
  rw [criterion hd] at fail
  push Not at fail
  obtain ⟨k,hs⟩ := fail
  obtain ⟨c,hc,ne,_,fit⟩ := invisible hd k hs
  let cost := fun n => (record 0 c (probe n + δ n))^2
  have s : Summable cost := by simpa [fitsData,cost] using fit
  let C := ∑' n, cost n
  have hC : 0 ≤ C := tsum_nonneg (fun n => sq_nonneg _)
  let a := B/(B+C+1)
  have ha : 0 < a := by unfold a; positivity
  have small : a ≤ 1 := (div_le_one (by positivity : 0 < B+C+1)).mpr (by linarith)
  let b := fun j => a*c j
  have e (t : ℝ) : record 0 b t = a*record 0 c t := by
    unfold record
    rw [← tsum_mul_left]
    apply tsum_congr
    intro j
    unfold wave b
    ring
  refine ⟨b,?_,mul_ne_zero ha.ne' ne,?_,?_⟩
  · intro j
    unfold b
    rw [abs_mul,abs_of_pos ha]
    exact (mul_le_of_le_one_right ha.le (hc j)).trans small
  · simpa only [fitsData,Pi.zero_apply,sub_zero,e,mul_pow,cost] using s.mul_left (a^2)
  · simp_rw [e,mul_pow,tsum_mul_left]
    change a^2*C < B
    have u : a*C < B := by
      unfold a
      rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith : a^2 ≤ a) hC) u

end DeepThought.EchoCriterion
