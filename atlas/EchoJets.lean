import EchoCriterion
noncomputable section
namespace DeepThought.EchoJets
open AlignedTail ShrinkingEcho EchoCriterion Filter Topology Real

def jet (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | k+1 => dslope (jet f k) 0

def coeff (c : ℕ → ℝ) (k : ℕ) := jet (whole c) k 0
def cost (δ : ℕ → ℝ) (k : ℕ) (n : ℕ) := (|δ n|^k)^2
def share (δ c b : ℕ → ℝ) := ∃ y, fitsData δ y c ∧ fitsData δ y b

theorem analytic {c : ℕ → ℝ} (hc : bounded c) (k : ℕ) :
    AnalyticAt ℂ (jet (whole c) k) 0 := by
  induction k with
  | zero => exact (entire hc).analyticAt 0
  | succ k ih => exact ih.dslope 0

theorem expansion {c b : ℕ → ℝ} (k : ℕ) (h : ∀ j < k, coeff c j = coeff b j) (t : ℝ) :
    |record 0 c t - record 0 b t| =
      |t|^k * ‖jet (whole c) k t - jet (whole b) k t‖ := by
  induction k with
  | zero => simp [jet,restrict,← Complex.ofReal_sub]
  | succ k ih =>
    have step (f : ℂ → ℂ) : (t:ℂ)*jet f (k+1) t = jet f k t - jet f k 0 := by
      simpa only [jet,sub_zero,smul_eq_mul] using sub_smul_dslope (jet f k) 0 (t:ℂ)
    have e : jet (whole c) k t - jet (whole b) k t =
        (t:ℂ)*(jet (whole c) (k+1) t - jet (whole b) (k+1) t) := by
      rw [mul_sub,step,step,show jet (whole c) k 0 = jet (whole b) k 0 from h k (by omega)]
      ring
    rw [ih (fun j hj => h j (by omega)),e,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      pow_succ,mul_assoc]

theorem transferBack {c δ y : ℕ → ℝ} (hc : bounded c)
    (h : Summable (fun n => (record 0 c (δ n)-y n)^2)) : fitsData δ y c := by
  have g : Summable (fun n => (5*w n/2)^2) := by
    have u := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ (1/5:ℝ)^2)
      (by norm_num)).mul_left ((5/2:ℝ)^2)
    convert u using 1
    funext n
    rw [w,← pow_mul, Nat.mul_comm 2 n,pow_mul]
    ring
  apply ((g.add h).mul_left 2).of_nonneg_of_le (fun n => sq_nonneg _)
  intro n
  have q := sq_le_sq.mpr ((approx hc n (δ n)).trans (le_abs_self _))
  nlinarith [sq_nonneg (record 0 c (probe n+δ n)-2*record 0 c (δ n)+y n)]

theorem equivalent {c b δ : ℕ → ℝ} (hc : bounded c) (hb : bounded b) :
    share δ c b ↔ Summable (fun n => (record 0 c (δ n)-record 0 b (δ n))^2) := by
  constructor
  · rintro ⟨y,p,q⟩
    apply (((transfer hc p).add (transfer hb q)).mul_left 2).of_nonneg_of_le
      (fun n => sq_nonneg _)
    intro n
    nlinarith [sq_nonneg (record 0 c (δ n)+record 0 b (δ n)-2*y n)]
  · intro h
    exact ⟨fun n => record 0 b (δ n), transferBack hc h, transferBack hb (by simp)⟩

theorem limitJet {δ c b : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (hc : bounded c) (hb : bounded b) (k : ℕ) :
    Tendsto (fun n => ‖jet (whole c) k (δ n) - jet (whole b) k (δ n)‖) atTop
      (𝓝 ‖coeff c k - coeff b k‖) := by
  have u : Tendsto (fun n => (δ n:ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hd
  exact (((analytic hc k).continuousAt.tendsto.sub (analytic hb k).continuousAt.tendsto).norm.comp u)

theorem finiteJet {δ c b : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (hc : bounded c) (hb : bounded b) (K : ℕ)
    (below : ∀ k < K, ¬ Summable (cost δ k)) (above : Summable (cost δ K)) :
    share δ c b ↔ ∀ k < K, coeff c k = coeff b k := by
  rw [equivalent hc hb]
  constructor
  · intro s k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_contra ne
      let a := ‖coeff c k - coeff b k‖/2
      have ha : 0 < a := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
      apply below k hk
      apply Summable.of_norm_bounded_eventually (s.mul_right (a^2)⁻¹)
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [(limitJet hd hc hb k).eventually
        (lt_mem_nhds (show a < ‖coeff c k - coeff b k‖ from half_lt_self
          (norm_pos_iff.mpr (sub_ne_zero.mpr ne))))] with n hn
      rw [cost,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs (record 0 c _ - _),
        expansion k (fun j hj => ih j hj (by omega)),mul_pow,← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hn.le 2) (sq_nonneg _)
  · intro same
    let M := ‖coeff c K - coeff b K‖+1
    apply Summable.of_norm_bounded_eventually (above.mul_right (M^2))
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [(limitJet hd hc hb K).eventually
      (gt_mem_nhds (show ‖coeff c K - coeff b K‖ < M by unfold M; linarith))] with n hn
    rw [cost,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs,expansion K same,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn.le 2) (sq_nonneg _)

theorem powerCost (p : ℝ) (k : ℕ) :
    Summable (cost (powerDelay p) k) ↔ 1 < 2*p*k := by
  have eq : cost (powerDelay p) k = fun n : ℕ =>
      1 / ((↑(n+2):ℝ)^(2*p*k)) := by
    funext n
    unfold cost powerDelay
    rw [abs_of_pos (by positivity : 0 < 1/((n:ℝ)+2)^p),← pow_mul,div_pow,one_pow,
      ← Real.rpow_mul_natCast (by positivity)]
    push_cast
    ring_nf
  rw [eq]
  exact (summable_nat_add_iff (f:=fun n : ℕ => 1/(n:ℝ)^(2*p*k)) 2).trans
    Real.summable_one_div_nat_rpow

theorem powerJet {p : ℝ} (hp : 0 < p) {c b : ℕ → ℝ} (hc : bounded c) (hb : bounded b) :
    share (powerDelay p) c b ↔ ∀ k : ℕ, 2*p*k ≤ 1 → coeff c k = coeff b k := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have hd : Tendsto (powerDelay p) atTop (𝓝 0) := by
    unfold powerDelay
    simpa [Pi.inv_def,one_div,Function.comp_def] using
      ((tendsto_rpow_atTop hp).comp ht).inv_tendsto_atTop
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(2*p))
  have ex : ∃ j : ℕ, 1 < 2*p*j := ⟨k,by
    rw [div_lt_iff₀ (by positivity : 0 < 2*p)] at hk; linarith⟩
  let K := Nat.find ex
  have top : 1 < 2*p*K := Nat.find_spec ex
  have iffK (j : ℕ) : j < K ↔ 2*p*j ≤ 1 := by
    constructor
    · intro hj
      exact le_of_not_gt (Nat.find_min ex hj)
    · intro hj
      by_contra! h
      have e : (K:ℝ) ≤ j := by exact_mod_cast h
      nlinarith
  rw [finiteJet hd hc hb K (fun j hj => by rw [powerCost]; exact not_lt.mpr ((iffK j).mp hj))
    ((powerCost p K).mpr top)]
  simp only [iffK]

theorem flip {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (a : ℂ)
    (h : ∀ z, f (-z) = a*f z) : ∀ z, dslope f 0 (-z) = (-a)*dslope f 0 z := by
  have e (z : ℂ) (hz : z ≠ 0) : dslope f 0 (-z) = (-a)*dslope f 0 z := by
    apply mul_left_cancel₀ hz
    have m (u : ℂ) : u * dslope f 0 u = f u - f 0 := by
      simpa using sub_smul_dslope f 0 u
    have u := m (-z)
    rw [h,neg_mul] at u
    have v := h 0
    rw [neg_zero] at v
    linear_combination -u + a*(m z) + v
  intro z
  by_cases hz : z = 0
  · subst z
    have l := (hf.dslope 0).continuousAt
    have p : Tendsto (fun z : ℂ => dslope f 0 (-z)) (𝓝[≠] 0) (𝓝 (dslope f 0 (-0))) := by
      rw [neg_zero]
      exact (l.tendsto.comp (by simpa using
        (continuous_neg.tendsto (0:ℂ)) : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0))).mono_left
          nhdsWithin_le_nhds
    have q : Tendsto (fun z : ℂ => (-a)*dslope f 0 z) (𝓝[≠] 0) (𝓝 ((-a)*dslope f 0 0)) :=
      (l.tendsto.const_mul (-a)).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (p.congr' (eventually_mem_nhdsWithin.mono fun x hx => e x hx)) q
  exact e z hz

theorem evenZero {c : ℕ → ℝ} (hc : bounded c) (m : ℕ) : coeff c (2*m) = 0 := by
  have odd (j : ℕ) : ∀ z, jet (whole c) (2*j) (-z) = (-1)*jet (whole c) (2*j) z := by
    induction j with
    | zero =>
      intro z
      simp [jet,whole,tone,← tsum_neg]
    | succ j ih =>
      have h := flip (analytic hc (2*j)) (-1) ih
      have g := flip (analytic hc (2*j+1)) (-(-1)) h
      rw [show 2*(j+1) = 2*j+1+1 by omega]
      simpa only [neg_neg,jet] using g
  have e := odd m 0
  rw [neg_zero,neg_one_mul] at e
  unfold coeff
  linear_combination e / 2

theorem oddOrders {p : ℝ} (hp : 0 < p) {c b : ℕ → ℝ} (hc : bounded c) (hb : bounded b) :
    share (powerDelay p) c b ↔
      ∀ m : ℕ, 2*p*(2*(m:ℝ)+1) ≤ 1 → coeff c (2*m+1) = coeff b (2*m+1) := by
  rw [powerJet hp hc hb]
  constructor
  · intro h m hm
    exact h _ (by push_cast; exact hm)
  · intro h k hk
    rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
    · rw [hj,← two_mul,evenZero hc,evenZero hb]
    · rw [hj] at hk ⊢
      exact h _ (by push_cast at hk; exact hk)

end DeepThought.EchoJets
