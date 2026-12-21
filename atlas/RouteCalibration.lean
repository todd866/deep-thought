import ParityCurrent
namespace DeepThought.RouteCalibration
open Real DeepThought.HiddenCurrent DeepThought.ParityCurrent
noncomputable section

/-- Symmetric corruption of the collective bit after reading the parity. -/
def seen (t e : ℝ) (x y k : Bool) :=
  (1-e)*route t x y k + e*route t x y (!k)

def transcript (t e : ℝ) (x : Bool) : List (Bool × Bool) → ℝ
  | [] => 1
  | (y,k) :: tail => seen t e x y k * transcript t e y tail

theorem aliases {t u e d : ℝ}
    (h : (1-2*e)*(2*share t-1) = (1-2*d)*(2*share u-1))
    (x y k : Bool) : seen t e x y k = seen u d x y k := by
  cases x <;> cases y <;> cases k <;> norm_num [seen,route,visible,pi0] <;> linarith

theorem sameHistory {t u e d : ℝ}
    (h : (1-2*e)*(2*share t-1) = (1-2*d)*(2*share u-1))
    (x : Bool) (ys : List (Bool × Bool)) :
    transcript t e x ys = transcript u d x ys := by
  induction ys generalizing x with
  | nil => rfl
  | cons p ys ih => rcases p with ⟨y,k⟩; rw [transcript,transcript,aliases h,ih]

/-- Pick any positive baseline drive u. Even imperfect detectors whose
error never reaches the baseline minority probability can mask unbounded
entropy production. -/
theorem ambiguity {u : ℝ} (hu : 0 < u) (M : ℝ) :
    ∃ t e : ℝ, u < t ∧ M < production t ∧ 0 < e ∧ e < 1-share u ∧
      ∀ x ys, transcript t e x ys = transcript u 0 x ys := by
  let t := 2 + 10 * |M| + u
  have ht : 2 ≤ t := by unfold t; linarith [abs_nonneg M]
  have gt : u < t := by unfold t; linarith [abs_nonneg M]
  have et : 3 ≤ exp t := by linarith [add_one_le_exp t]
  have r : 1/2 ≤ (exp t - 1)/(exp t + 1) := by
    apply (le_div_iff₀ (by positivity : 0 < exp t + 1)).mpr; linarith
  have big : M < production t := by
    rw [entropy]
    have z := mul_le_mul_of_nonneg_right r (by linarith : 0 ≤ t)
    have a : t = 2 + 10 * |M| + u := rfl
    linarith [le_abs_self M,abs_nonneg M]
  have lo : 1/2 < share u := by
    unfold share
    apply (lt_div_iff₀ (by positivity : 0 < 1+exp u)).mpr
    linarith [add_one_le_exp u]
  have lt : share u < share t := by
    unfold share
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith [exp_lt_exp.mpr gt]
  have hi : share t < 1 := by
    unfold share; exact (div_lt_one (by positivity)).mpr (by linarith)
  have pos : 0 < 2*share t-1 := by linarith
  let e := (share t-share u)/(2*share t-1)
  refine ⟨t,e,gt,big,div_pos (sub_pos.mpr lt) pos,?_,?_⟩
  · apply (div_lt_iff₀ pos).mpr
    nlinarith [mul_pos (sub_pos.mpr hi) (sub_pos.mpr lo)]
  · apply sameHistory
    unfold e; field_simp; ring

/-- On a visible change q is the chance that the route matches the
departing state. The two sensors independently flip the same true bit. -/
def readProb (q e : ℝ) := q*(1-e) + (1-q)*e
def agree (e d : ℝ) := (1-e)*(1-d) + e*d
def bias (q : ℝ) := 2*q-1

theorem agreementBias (e d : ℝ) :
    bias (agree e d) = (1-2*e)*(1-2*d) := by unfold bias agree; ring

theorem calibrate (q : ℝ) {e d : ℝ} (he : e < 1/2) (hd : d < 1/2) :
    bias (readProb q e) * bias (readProb q d) / bias (agree e d) = (bias q)^2 := by
  rw [agreementBias]
  have a : 0 < 1-2*e := by linarith
  have b : 0 < 1-2*d := by linarith
  apply (div_eq_iff (mul_pos a b).ne').mpr
  unfold bias readProb; ring

theorem identify {q z e d f g : ℝ} (he : e < 1/2) (hd : d < 1/2)
    (hf : f < 1/2) (hg : g < 1/2)
    (a : readProb q e = readProb z f) (b : readProb q d = readProb z g)
    (c : agree e d = agree f g) : q = z := by
  have h := calibrate q he hd
  rw [a,b,c,calibrate z hf hg] at h
  have split := sq_eq_sq_iff_eq_or_eq_neg.mp h
  unfold bias at split
  unfold readProb at a
  rcases split with s|s
  · linarith
  have v : 0 < 1-e-f := by linarith
  have k : (q-z)*(1-e-f) = 0 := by
    linear_combination a + ((e-f)/2) * s
  exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right v.ne')

theorem identifyDrive {t u e d f g : ℝ} (he : e < 1/2) (hd : d < 1/2)
    (hf : f < 1/2) (hg : g < 1/2)
    (a : readProb (share t) e = readProb (share u) f)
    (b : readProb (share t) d = readProb (share u) g)
    (c : agree e d = agree f g) : t = u := by
  have h := identify he hd hf hg a b c
  unfold share at h
  have v := (div_eq_div_iff (by positivity) (by positivity)).mp h
  apply Real.exp_injective; linarith


theorem multiAgreement (e : ℝ) (n : ℕ) :
    bias (agree (noisy e 0 n) (noisy e 0 n)) = (1-2*e)^(2*n) := by
  have h : 1-2*noisy e 0 n = (1-2*e)^n := by linarith [attenuation e 0 n]
  rw [agreementBias,h,Nat.mul_comm 2 n,pow_mul,sq]

/-- Second moment of an agreement sign is 1. Its variance about its
mean is the following weighted squared deviation. -/
def variance (p : ℝ) := p*(1-bias p)^2 + (1-p)*(-1-bias p)^2

theorem relative (e : ℝ) (n : ℕ) (he : e < 1/2) :
    let p := agree (noisy e 0 n) (noisy e 0 n)
    variance p / (bias p)^2 = 1 / (1-2*e)^(4*n) - 1 := by
  have v (p : ℝ) : variance p = 1 - (bias p)^2 := by unfold variance bias; ring
  have pos : 0 < 1 - 2*e := by linarith
  dsimp only
  rw [v,multiAgreement,← pow_mul,show 2*n*2 = 4*n by ring]
  field_simp
  <;> ring

/-- Shared sensor noise can create perfect agreement while moving the
route bias from 9/10 to 3/4. -/
theorem sharedError :
    readProb (9/10) (3/16) = readProb (3/4) 0 ∧
    agree 0 0 = 1 ∧ agree (3/16) (3/16) < 1 := by
  norm_num [readProb,agree]

/-- Calibrate before compression. Each local comparison measures the
nth root of the aggregate agreement bias. -/
theorem localFirst (e d : ℝ) (n : ℕ) :
    bias (agree (noisy e 0 n) (noisy d 0 n)) = (bias (agree e d))^n := by
  have h (r : ℝ) : 1-2*noisy r 0 n = (1-2*r)^n := by linarith [attenuation r 0 n]
  rw [agreementBias,h,h,agreementBias,mul_pow]

/-- Independent channel pairs in a trial permit this exact comparison
between order-one and order-n statistical relative variances. -/
theorem localGain (e : ℝ) (he : e < 1/2) (n : ℕ) (hn : 1 ≤ n) (hp : 0 ≤ e) :
    let p := agree (noisy e 0 n) (noisy e 0 n)
    variance (agree e e) / (bias (agree e e))^2 ≤ variance p / (bias p)^2 := by
  have h := relative e 1 he
  have j : noisy e 0 1 = e := by simp [noisy]
  rw [j] at h
  dsimp only
  rw [h,relative e n he]
  have a : 0 < 1-2*e := by linarith
  have z : (1-2*e)^(4*n) ≤ (1-2*e)^(4*1) :=
    pow_le_pow_of_le_one a.le (by linarith) (by omega)
  linarith [one_div_le_one_div_of_le (pow_pos a (4*n)) z]
end
end DeepThought.RouteCalibration
