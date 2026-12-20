import FiniteBits

namespace DeepThought.Horizon
open Complex DeepThought.ClockPrecision DeepThought.EnergyTail
open DeepThought.CollectiveRead DeepThought.SparseEar DeepThought.FiniteBits
noncomputable section

theorem speed (z : Phases ℕ) (a s h : ℝ) :
    |value z a (s+h) - value z a s| ≤ 8*|h| := by
  unfold value
  rw [add_sub_add_right_eq_sub,← sub_re]
  apply (abs_re_le_norm _).trans
  have g := (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
    (4*|h|)
  rw [show 8*|h| = 4*|h| *(1-1/2)⁻¹ by ring]
  apply ((audible _ (finiteSignal z) (s+h)).hasSum.sub
    (audible _ (finiteSignal z) s).hasSum).norm_le_of_bounded g
  intro j
  have loop : tone (s+h) j = tone s j * tone h j := by
    rw [tone,mul_add,add_div,ofReal_add,add_mul,exp_add]; rfl
  have small : ‖tone h j - 1‖ ≤ 4*|h| := by
    apply (chord _).trans
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : 0 < (4:ℝ)^j)]
    exact (div_le_self (by positivity) (one_le_pow₀ (by norm_num))).trans
      (mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg _))
  simp only [loop,← mul_sub, norm_mul]
  rw [show tone s j * tone h j - tone s j = tone s j * (tone h j - 1) by ring,
    norm_mul,show ‖tone s j‖ = 1 by simp only [tone,norm_exp_ofReal_mul_I],one_mul,
    size,amp,mul_comm (4*|h|)]
  exact mul_le_mul_of_nonneg_left small (by positivity)

def pairState (d : ℕ) (sign : Bool) : Phases ℕ :=
  fun j => if j = d then (if sign then ⟨I,norm_I⟩ else ⟨-I,by simp⟩) else ⟨1,norm_one⟩

theorem distance (d : ℕ) :
    amp d < ‖coeff (pairState d true) d - coeff (pairState d false) d‖ := by
  simp only [coeff,pairState,ite_true,ite_false,Bool.false_eq_true,mul_neg,sub_neg_eq_add,
    ← two_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (DeepThought.EnergyTail.pos d),Complex.norm_ofNat]
  linarith [DeepThought.EnergyTail.pos d]

theorem blind (d : ℕ) (t : ℝ) (ht : |t| ≤ 4^d/1024) :
    |value (pairState d true) 0 t - value (pairState d false) 0 t| ≤ 2*amp (d+8) := by
  unfold value
  rw [add_zero,add_zero,← sub_re,← subtract _ _ (finiteSignal _) (finiteSignal _)]
  unfold hear
  rw [tsum_eq_single d]
  · have h : |Real.pi * t / 4^d| ≤ 1/256 := by
      rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : 0 < (4:ℝ)^d)]
      apply (div_le_iff₀ (by positivity)).mpr
      linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg t)]
    have sin := Real.abs_sin_le_abs.trans h
    simp [coeff,pairState,mul_re,mul_im]
    have h' := mul_le_mul_of_nonneg_left sin (DeepThought.EnergyTail.pos d).le
    rw [show amp (d+8) = amp d / 256 by unfold amp; rw [pow_add]; ring]
    rw [abs_of_pos (add_pos (DeepThought.EnergyTail.pos d) (DeepThought.EnergyTail.pos d)),
      tone,exp_ofReal_mul_I_im]
    linarith
  · intro j hj
    simp [coeff,pairState,hj]

theorem hidden (d : ℕ) :
    ∃ z w : Phases ℕ, ∃ y : ℝ → ℝ, amp d < ‖coeff z d - coeff w d‖ ∧
      ∀ t : ℝ, |t| ≤ 4^d/1024 →
        |y t - value z 0 t| ≤ amp (d+8) ∧ |y t - value w 0 t| ≤ amp (d+8) := by
  refine ⟨pairState d true,pairState d false,
    fun t => (value (pairState d true) 0 t + value (pairState d false) 0 t)/2,
    distance d,?_⟩
  intro t ht
  have h := abs_le.mp (blind d t ht)
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

def base : ℕ → ℝ
  | 0 => 0
  | i+1 => 2^i/2

theorem covers {N : ℕ} {s : ℝ} (h : target N s) :
    ∃ i : Fin (2*N+1), base i = s := by
  rcases h with rfl|⟨k,hk,rfl|rfl⟩
  · exact ⟨⟨0,by omega⟩,rfl⟩
  · refine ⟨⟨2*k+2,by omega⟩,?_⟩
    change (2:ℝ)^(2*k+1)/2 = _
    rw [pow_succ,pow_mul,show (2:ℝ)^2 = 4 by norm_num]; ring
  · refine ⟨⟨2*k+1,by omega⟩,?_⟩
    change (2:ℝ)^(2*k)/2 = _
    rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num]

def step (N : ℕ) : ℝ := amp N / (8*(N+1))
def visit (N i r : ℕ) : ℝ := 4^N + base i + r * step N

theorem stepBound (N : ℕ) : 0 < step N ∧ (N+1 : ℝ)*step N ≤ 1/8 := by
  have p : (N+1 : ℝ)*step N = amp N / 8 := by unfold step; field_simp
  rw [p]
  exact ⟨by unfold step amp; positivity,div_le_div_of_nonneg_right
    (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)⟩

theorem ordered (N i j r u : ℕ) (hr : r < N) (h : i < j ∨ i = j ∧ r < u) :
    visit N i r < visit N j u := by
  have p := stepBound N
  unfold visit
  rcases h with l|⟨rfl,l⟩
  · have mono : StrictMono base := by
      apply strictMono_nat_of_lt_succ
      rintro (_|k)
      · norm_num [base]
      · simp only [base,pow_succ]; linarith [show 0 < (2:ℝ)^k by positivity]
    have gap : base i + 1/2 ≤ base (i+1) := by
      cases i with
      | zero => norm_num [base]
      | succ k => simp only [base,pow_succ]; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=k)]
    have t : (r:ℝ) ≤ N+1 := by exact_mod_cast (show r ≤ N+1 by omega)
    linarith [mono.monotone (show i+1 ≤ j from l),mul_le_mul_of_nonneg_right t p.1.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) u) p.1.le]
  · exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast l) p.1) _

theorem deadline (d i r : ℕ) (hi : i < 2*(d+9)+1) (hr : r < d+9) :
    visit (d+9) i r ≤ 524288*4^d := by
  let N := d+9
  have b : base i ≤ 4^N/2 := by
    cases i with
    | zero => rw [base]; positivity
    | succ k =>
      rw [base,show (4:ℝ)^N = 2^(2*N) by rw [pow_mul]; norm_num]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (show k ≤ 2*N by unfold N; omega)) (by norm_num)
  have p := stepBound N
  have t : (r:ℝ) ≤ N+1 := by exact_mod_cast (show r ≤ N+1 by unfold N; omega)
  have scale : (4:ℝ)^N = 262144*4^d := by unfold N; rw [pow_add]; ring
  change 4^N + base i + r * step N ≤ _
  linarith [mul_le_mul_of_nonneg_right t p.1.le,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=N)]

def sample (z : Phases ℕ) (a : ℝ) (e : ℝ → ℝ) (N i r : ℕ) :=
  value z a (visit N i r) + e (visit N i r)

def bits (z : Phases ℕ) (a : ℝ) (e : ℝ → ℝ) (N : ℕ) (i : Fin (2*N+1)) (r : Fin N) : Bool :=
  let u := sample z a e N i
  decide (center u r < u r)

theorem near (z : Phases ℕ) (a : ℝ) (e : ℝ → ℝ) (d i r : ℕ)
    (hr : r < d+9) (he : ∀ t, |e t| ≤ amp (d+8)) :
    |sample z a e (d+9) i r - value z a (4^(d+9)+base i)| ≤ 3*amp (d+9) := by
  let N := d+9
  have t : (r:ℝ) ≤ N+1 := by exact_mod_cast (show r ≤ N+1 by unfold N; omega)
  have m := mul_le_mul_of_nonneg_right t (stepBound N).1.le
  have scale : (N+1 : ℝ)*step N = amp N / 8 := by unfold step; field_simp
  have h := speed z a (4^N+base i) (r*step N)
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (stepBound N).1.le)] at h
  have b : amp (d+8) = 2*amp N := by
    change amp (d+8) = 2*amp (d+8+1)
    unfold amp; rw [pow_succ]; ring
  have f := he (visit N i r)
  rw [b] at f
  change |value z a (visit N i r) + e (visit N i r) - value z a (4^N+base i)| ≤ 3*amp N
  unfold visit at f ⊢
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp f).1,(abs_le.mp f).2,(abs_le.mp h).1,(abs_le.mp h).2]

theorem resolve (z w : Phases ℕ) (a b : ℝ) (e f : ℝ → ℝ) (d : ℕ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (he : ∀ t, |e t| ≤ amp (d+8)) (hf : ∀ t, |f t| ≤ amp (d+8))
    (same : bits z a e (d+9) = bits w b f (d+9)) (j : ℕ) :
    ‖coeff z j - coeff w j‖ ≤ amp d := by
  let N := d+9
  have p := DeepThought.EnergyTail.pos N
  refine (window z w a b (3*amp N) N N (by positivity) ?_ j).trans ?_
  · intro s hs
    obtain ⟨i,rfl⟩ := covers hs
    let u := sample z a e N i
    let v := sample w b f N i
    have eq (r : ℕ) (hr : r ≤ N) : center u r = center v r := by
      induction r with
      | zero => rfl
      | succ r ih =>
        have bit : decide (center u r < u r) = decide (center v r < v r) :=
          congrFun (congrFun same i) ⟨r,hr⟩
        have iff : (center u r < u r) ↔ (center v r < v r) := by simpa using bit
        simp only [center,ih (by omega)]
        rw [ih (by omega)] at iff
        simp only [iff]
    exact ⟨center v N,⟨ha,u,eq N le_rfl,fun r hr => ⟨N,le_rfl,near z a e d i r hr he⟩⟩,
      ⟨hb,v,rfl,fun r hr => ⟨N,le_rfl,near w b f d i r hr hf⟩⟩⟩
  · have scale : amp N = amp d / 512 := by unfold N amp; rw [pow_add]; ring
    linarith

end
end DeepThought.Horizon
