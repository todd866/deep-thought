import PairTransfer

namespace DeepThought.PhaseEcho
open Real Finset PairTransfer
noncomputable section
variable {m : ℕ}

def profile (z : Fin m → ℝ) (t : ℝ) := ∑ i, shift (z i+t)
def position (x n : ℝ) (z : Fin m → ℝ) (t : ℝ) :=
  x + (profile z t - profile z 0)/(2*n)

theorem law (x n : ℝ) (z : Fin m → ℝ) (t s : ℝ) :
    position (position x n z t) n (fun i => z i+t) s = position x n z (t+s) := by
  unfold position profile
  simp only [add_zero, add_assoc]
  ring

theorem velocity (x n : ℝ) (z : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (position x n z)
      ((∑ i, 2*(√3*cos (z i+t)/(1+(√3*sin (z i+t))^2)))/(2*n)) t := by
  have h (i : Fin m) : HasDerivAt (fun r => shift (z i+r))
      (2*(√3*cos (z i+t)/(1+(√3*sin (z i+t))^2))) t := by
    unfold shift
    convert ((((hasDerivAt_id' t).const_add (z i)).sin.const_mul (√3)).arctan.const_mul 2) using 1
    ring
  have d : HasDerivAt (profile z)
      (∑ i, 2*(√3*cos (z i+t)/(1+(√3*sin (z i+t))^2))) t := by
    unfold profile
    exact HasDerivAt.fun_sum (fun i _ => h i)
  exact ((d.sub_const (profile z 0)).div_const (2*n)).const_add x

theorem halfway (x n : ℝ) (z : Fin m → ℝ) :
    position x n z π = x + profile z π/n := by
  have e : profile z π = -profile z 0 := by simp [profile, halfTurn, sum_neg_distrib]
  unfold position
  rw [e]
  ring

theorem echo (x n : ℝ) (z : Fin m → ℝ) : position x n z (2*π) = x := by
  simp [position, profile, shift]

theorem hidden (u : ℝ) :
    (∫ z in (0:ℝ)..2*π, cos (u-(shift z-shift (z-π))/2)) = 0 := by
  have h (z : ℝ) : (shift z-shift (z-π))/2 = shift z := by
    have e := halfTurn (z-π)
    rw [sub_add_cancel] at e
    linarith
  simp_rw [h]
  exact omitPhase u

/-- Two different log-prime rates cannot hit positive integer multiples
of the same phase unit simultaneously. This covers half and full turns. -/
theorem separate {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hb : 0 < b) {t u : ℝ} (ht : t ≠ 0)
    (e : log p * t = a * u) (f : log q * t = b * u) : False := by
  have l : (b:ℝ) * log p = (a:ℝ) * log q := by
    apply mul_right_cancel₀ ht
    rw [mul_assoc, mul_assoc, e, f]
    ring
  rw [← log_pow, ← log_pow] at l
  have pp : 0 < p := hp.pos
  have pq : 0 < q := hq.pos
  have eq : p^b = q^a := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_pow, Nat.cast_pow]
    exact Real.log_injOn_pos (show 0 < (p:ℝ)^b by positivity)
      (show 0 < (q:ℝ)^a by positivity) l
  have d : p ∣ q^a := eq ▸ dvd_pow_self p hb.ne'
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow d))

def delta (z d : ℝ) := (shift (z+d) - shift z)/2

theorem displacement (z d : ℝ) : |delta z d| ≤ √3 * |d| := by
  have inc (a b : ℝ) (h : a < b) : |arctan b - arctan a| ≤ b-a := by
    obtain ⟨x,_,e⟩ := exists_hasDerivAt_eq_slope arctan (fun u => 1/(1+u^2))
      h continuous_arctan.continuousOn (fun u _ => by simpa [one_div] using hasDerivAt_arctan u)
    rw [abs_of_pos (sub_pos.mpr (arctan_strictMono h))]
    apply (div_le_one (sub_pos.mpr h)).mp
    rw [← e]
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  have lip (a b : ℝ) : |arctan a - arctan b| ≤ |a-b| := by
    rcases lt_trichotomy a b with h|h|h
    · rw [abs_sub_comm, abs_of_neg (sub_neg.mpr h), neg_sub]
      exact inc a b h
    · simp [h]
    · rw [abs_of_pos (sub_pos.mpr h)]
      exact inc b a h
  rw [show delta z d = arctan (√3*sin (z+d)) - arctan (√3*sin z) by
    unfold delta shift
    ring]
  refine (lip _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (by simpa using abs_sin_sub_sin_le (z+d) z) (sqrt_nonneg _)

/-- The scaled displacement stays on the linear branch of the flip law. -/
theorem noWrap (z w d e : ℝ) (hd : |d| ≤ 2*π*119/10000)
    (he : |e| ≤ 2*π*23/10000) :
    20 * |delta z d + delta w e| < π := by
  have b : √3 ≤ (7:ℝ)/4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have u := (displacement z d).trans (mul_le_mul b hd (abs_nonneg _) (by norm_num))
  have v := (displacement w e).trans (mul_le_mul b he (abs_nonneg _) (by norm_num))
  linarith [abs_add_le (delta z d) (delta w e), Real.pi_pos]

/-- Small phase oscillations give a quadratic loss of correlation. -/
theorem localLoss {x : ℝ} (h : |x| ≤ 1) :
    0 ≤ cos x ∧ x^2/4 ≤ 1 - cos x := by
  have s : x^2 ≤ 1 := by simpa using sq_le_sq.mpr (show |x| ≤ |(1:ℝ)| by simpa)
  have b := (abs_le.mp (Real.cos_bound h)).2
  rw [show |x|^4 = (x^2)^2 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs]] at b
  constructor
  · linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  · nlinarith [mul_le_mul_of_nonneg_left s (sq_nonneg x)]

/-- Aggregate independent characteristic factors without a dimension penalty. -/
theorem collectiveLoss (c w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (gap : ∀ i, w i / 10 ≤ 1 - c i)
    (s : Finset (Fin m)) (budget : ∑ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, w i) / 20 ≤ 1 - ∏ i ∈ s, c i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi] at budget ⊢
    rw [prod_insert hi]
    have t : ∑ j ∈ s, w j ≤ 1 := by linarith [hw i]
    have a := mul_le_mul_of_nonneg_left
      (show ∏ j ∈ s, c j ≤ 1 - (∑ j ∈ s, w j)/20 by linarith [ih t]) (hc i)
    have b := mul_le_mul_of_nonneg_right (gap i)
      (show 0 ≤ 1 - (∑ j ∈ s, w j)/20 by linarith)
    nlinarith [mul_le_mul_of_nonneg_left t (hw i), hw i]

/-- Add one increment after the two odd cross terms vanish.
S and w are squared residual budgets. -/
theorem fourthStep {S w a b u v : ℝ} (ha : a ≤ 3*S) (hb : b ≤ 27*S^2)
    (hu : u ≤ 3*w) (hv : v ≤ 9*w^2) (hs : 0 ≤ S) (pu : 0 ≤ u) :
    b + 6*a*u + v ≤ 27*(S+w)^2 := by
  nlinarith [mul_le_mul ha hu pu (by positivity : (0:ℝ) ≤ 3*S), sq_nonneg w]

theorem quarticLoss (x : ℝ) : x^2 - x^4 ≤ 4*(1-cos x) := by
  by_cases h : |x| ≤ 1
  · linarith [(localLoss h).2, show 0 ≤ x^4 by positivity]
  · have a : 1 ≤ x^2 := by nlinarith [sq_abs x, lt_of_not_ge h]
    nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg x), cos_le_one x]

/-- Finite weighted form. X includes the sensor frequency,
and W is the squared residual budget after that scaling. -/
theorem momentLoss (p X : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i)
    {W : ℝ} (t : 0 ≤ W) (small : W ≤ 1/256)
    (second : 2*W/5 ≤ ∑ i, p i * (X i)^2)
    (fourth : ∑ i, p i * (X i)^4 ≤ 27*W^2) :
    W/16 ≤ ∑ i, p i * (1-cos (X i)) := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (quarticLoss (X i)) (hp i))
  have rearr (i : Fin m) : p i * (4 * (1-cos (X i))) = 4 * (p i * (1-cos (X i))) := by ring
  simp only [rearr, mul_sub (p _) (_ ^ 2) (_ ^ 4), sum_sub_distrib, ← mul_sum] at h
  nlinarith [mul_le_mul_of_nonneg_left small t]

/-- Reflect an oscillator to handle a negative residual. -/
theorem reflectDelta (z d : ℝ) : delta (-z) (-d) = -delta z d := by
  unfold delta shift
  rw [← neg_add, sin_neg, sin_neg, mul_neg, mul_neg, arctan_neg, arctan_neg]
  ring

theorem residualChange (z d e : ℝ) :
    |delta z d - delta z e| ≤ √3 * |d-e| := by
  have a : delta z d - delta z e = delta (z+e) (d-e) := by
    unfold delta
    rw [show z+e+(d-e) = z+d by ring]
    ring
  rw [a]
  exact displacement _ _

/-- Consecutive block ranges telescope even for an arbitrarily long tail. -/
theorem blockBudget (hi lo : ℕ → ℝ) (n : ℕ)
    (h : ∀ j, 0 ≤ hi (j+1) ∧ hi (j+1) ≤ lo j ∧ lo j ≤ hi j) :
    (∑ j ∈ range n, (hi j - lo j)^2) + (hi n)^2 ≤ (hi 0)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    obtain ⟨a,b,c⟩ := h n
    nlinarith [mul_nonneg (sub_nonneg.mpr c) (a.trans b),
      mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ lo n + hi (n+1) by linarith)]

/-- A single large increment forces contrast if wraparound is controlled. -/
theorem absoluteLoss (x a : ℝ) (ha : 0 ≤ a) :
    a * |x| ≤ a^2 + (1-cos x) + a*x^2 := by
  by_cases h : |x| ≤ 1
  · nlinarith [(localLoss h).2, sq_nonneg (2*a-|x|), sq_abs x,
      mul_nonneg ha (sq_nonneg x)]
  · have u : |x| ≤ x^2 := by nlinarith [sq_abs x, lt_of_not_ge h]
    nlinarith [mul_le_mul_of_nonneg_left u ha, cos_le_one x]

/-- One random sign contributes a cosine to the characteristic function. -/
theorem gaussianFactor {x : ℝ} (h : |x| ≤ 1) :
    |cos x - exp (-(x^2/2))| ≤ x^4 := by
  have u := (abs_le.mp (Real.cos_bound h)).2
  rw [show |x|^4 = (x^2)^2 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs]] at u
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp (x^2/2))
    (exp_pos (-(x^2/2))).le
  rw [← exp_add, add_neg_cancel, exp_zero] at e
  have lo := add_one_le_exp (-(x^2/2))
  have a := mul_le_mul_of_nonneg_left lo (show 0 ≤ x^2/2 by positivity)
  apply abs_le.mpr
  constructor
  · linarith [one_sub_sq_div_two_le_cos (x := x), show 0 ≤ x^4 by positivity]
  · linarith [show 0 ≤ x^4 by positivity]

theorem gaussianProduct (v : Fin m → ℝ) (h : ∀ i, |v i| ≤ 1) (s : Finset (Fin m)) :
    |(∏ i ∈ s, cos (v i)) - exp (∑ i ∈ s, -((v i)^2/2))| ≤
      ∑ i ∈ s, (v i)^4 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, sum_insert hi, exp_add]
    have step (a b c d : ℝ) (ha : |a| ≤ 1) (hd : |d| ≤ 1) :
        |a*b-c*d| ≤ |a-c| + |b-d| := by
      rw [show a*b-c*d = (a-c)*d + a*(b-d) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hd)
        (mul_le_of_le_one_left (abs_nonneg _) ha)
    refine (step _ _ _ _ (abs_cos_le_one _) ?_).trans
      (add_le_add (gaussianFactor (h i)) ih)
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (sum_nonpos fun j _ => by exact neg_nonpos.mpr (by positivity))

/-- A polynomial minorant for the absolute normal speed. -/
theorem speedMinorant (x : ℝ) : 12*x^2 - x^4 ≤ 16*|x| := by
  have h := mul_nonneg (sq_nonneg (|x|-2)) (show 0 ≤ |x| * (|x|+4) by positivity)
  have e : 0 ≤ |x|^4 - 12*|x|^2 + 16*|x| := by linarith
  rw [show |x|^4 = (x^2)^2 by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs], sq_abs] at e
  linarith

/-- Finite weighted form of the lower bound on mean absolute normal speed. -/
theorem speedMean (p x : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i)
    (second : ∑ i, p i * (x i)^2 = 1)
    (fourth : ∑ i, p i * (x i)^4 ≤ 3) :
    9/16 ≤ ∑ i, p i * |x i| := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (speedMinorant (x i)) (hp i))
  simp only [mul_sub, mul_left_comm (p _) (12:ℝ), mul_left_comm (p _) (16:ℝ),
    sum_sub_distrib, ← mul_sum] at h
  linarith

/-- Convert a Cauchy-Schwarz bound on inward flux to a probability bound. -/
theorem entryTransfer {mass flux bad : ℝ} (hm : 9/32 ≤ mass) (hb : 0 ≤ bad)
    (cs : flux^2 ≤ bad/2) : (flux/mass)^2 ≤ 7*bad := by
  have p : 0 < mass := by linarith
  rw [div_pow, div_le_iff₀ (by positivity)]
  have b : (9/32:ℝ)^2 ≤ mass^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left b hb]

/-- At axial coordinate x on the chord with half-length h, the
shifted-sphere gate fires precisely L after entry and strictly before exit. -/
theorem writeGate {x h L : ℝ} (p : 0 < L) (q : 0 ≤ h) :
    ((x-L)^2 = h^2 ∧ x^2 < h^2) ↔ (x = L-h ∧ L < 2*h) := by
  constructor
  · rintro ⟨e,s⟩
    have b : x < h := by nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with a|a
    · linarith
    · constructor
      · linarith
      · linarith
  · rintro ⟨rfl,a⟩
    constructor
    · ring
    · nlinarith [mul_pos p (sub_pos.mpr a)]

theorem effectiveRadius {b R h L : ℝ} (p : 0 < L) (q : 0 ≤ h)
    (chord : b^2 + h^2 = R^2) :
    L < 2*h ↔ b^2 < R^2 - L^2/4 := by
  constructor
  · intro e
    nlinarith
  · intro e
    nlinarith

/-- The qualifying inner entry is g axial units before the midpoint. -/
theorem writeLag {g h L : ℝ} (p : 0 < L) (q : 0 ≤ g) (a : L < 2*h)
    (same : g^2 = h^2 - L^2/4) :
    L/2 < (L-h)-(-g) ∧ (L-h)-(-g) < L := by
  have u : h-L/2 < g := by nlinarith [mul_pos p (sub_pos.mpr a)]
  have v : g < h := by nlinarith [sq_pos_of_pos p]
  constructor <;> linarith

/-- If both endpoints of a segment start nearly maximal signed sums,
the original segment has small discrepancy, in either direction. -/
theorem returnSmall {M a b d : ℝ} (ha : M-1/4 < a) (hb : M-1/4 < b)
    (left : a-d ≤ M) (right : d+b ≤ M) : |d| < 1/4 := by
  rw [abs_lt]
  constructor <;> linarith

/-- A single boundary jump between equal-length return segments is impossible. -/
theorem isolatedJump {a b : ℝ} (ha : |a| < 1/4) (hb : |b| < 1/4)
    (jump : a-b = 1) : False := by
  linarith [(abs_lt.mp ha).2, (abs_lt.mp hb).1]

/-- The discrepancy of a one-step fractional-part difference telescopes. -/
theorem turnSum (f : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, (f j - f (j+1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

/-- Projecting the line onto a perpendicular disk produces a quadratic form. -/
theorem crossSection {x y a b : ℝ} (unit : a^2 + b^2 = 1) :
    (x*a + y*b)^2 + (x*b - y*a)^2 = x^2 + y^2 := by
  linear_combination (x^2+y^2)*unit

/-- Half-open phase band and its bounded correction. -/
def band (a old now y : ℝ) : ℝ := if now ≤ y ∧ y < a+old then 1 else 0
def liftPhase (x cut : ℝ) := x + (if x < cut then (1:ℝ) else 0)

theorem bandStep {a x y old now : ℝ} (hx : 0 ≤ x) (ux : x < 1)
    (hy : 0 ≤ y) (_uy : y < 1) (lo : 0 ≤ old) (hi : a+old < 1)
    (c : now ≤ a) (step : y = x+a ∨ y = x+a-1) :
    band a old now y - a = liftPhase x old - liftPhase y now := by
  unfold band liftPhase
  rcases step with h|h
  · have b : now ≤ y := by linarith
    have e : y < a+old ↔ x < old := by constructor <;> intro <;> linarith
    by_cases g : x < old <;> simp [b, not_lt.mpr b, e, g] <;> linarith
  · have b : y < a+old := by linarith
    have d : old ≤ x := by linarith
    by_cases g : now ≤ y
    · simp [b, not_lt.mpr d, g, not_lt.mpr g]; linarith
    · simp [b, not_lt.mpr d, g, lt_of_not_ge g]; linarith

theorem bandCount (a : ℝ) (x cut : ℕ → ℝ) (n : ℕ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hc : ∀ i, 1/20 ≤ cut i ∧ cut i ≤ 3/20)
    (ha : 3/20 ≤ a ∧ a < 17/20)
    (step : ∀ i, x (i+1) = x i+a ∨ x (i+1) = x i+a-1) :
    |∑ i ∈ range n, (band a (cut i) (cut (i+1)) (x (i+1)) - a)| < 11/10 := by
  have e (i : ℕ) := bandStep (hx i).1 (hx i).2 (hx (i+1)).1 (hx (i+1)).2
    (show 0 ≤ cut i by linarith [(hc i).1])
    (show a+cut i < 1 by linarith [(hc i).2, ha.2])
    (show cut (i+1) ≤ a by linarith [(hc (i+1)).2, ha.1]) (step i)
  have b (i : ℕ) : 1/20 ≤ liftPhase (x i) (cut i) ∧ liftPhase (x i) (cut i) < 23/20 := by
    unfold liftPhase
    split <;> constructor <;> linarith [(hx i).1, (hx i).2, (hc i).1, (hc i).2]
  simp_rw [e]
  rw [turnSum (fun i => liftPhase (x i) (cut i)), abs_lt]
  constructor <;> linarith [(b 0).1,(b 0).2,(b n).1,(b n).2]

/-- P k c says that a length-k block of count c is admissible.
Two length-n returns differ by one and permit adding or dropping
a copy of the original block. -/
def pairedReturns (P : ℕ → ℝ → Prop) : Prop :=
  ∀ k c, P k c → ∃ n : ℕ, k ≤ n ∧ ∃ u : ℝ,
    ∀ v : ℝ, v = u ∨ v = u+1 → P (n+k) (v+c) ∧ P (n-k) (v-c)

theorem growBlock {P : ℕ → ℝ → Prop} (pair : pairedReturns P)
    (rate : ℝ) {k : ℕ} {c : ℝ} (block : P k c) :
    ∃ j z, P j z ∧ |c-k*rate| + 1/2 ≤ |z-j*rate| := by
  obtain ⟨n,h,u,b⟩ := pair k c block
  obtain ⟨a,d⟩ := b u (Or.inl rfl)
  obtain ⟨e,f⟩ := b (u+1) (Or.inr rfl)
  by_cases s : 0 ≤ c-k*rate
  · rw [abs_of_nonneg s]
    by_cases t : u-n*rate ≤ -1/2
    · refine ⟨n-k,u-c,d,?_⟩
      rw [Nat.cast_sub h]
      linarith [neg_le_abs (u-c-((n:ℝ)-k)*rate)]
    · refine ⟨n+k,u+1+c,e,?_⟩
      rw [Nat.cast_add]
      linarith [le_abs_self (u+1+c-((n:ℝ)+k)*rate)]
  · rw [abs_of_neg (lt_of_not_ge s)]
    by_cases t : u-n*rate ≤ -1/2
    · refine ⟨n+k,u+c,a,?_⟩
      rw [Nat.cast_add]
      linarith [neg_le_abs (u+c-((n:ℝ)+k)*rate)]
    · refine ⟨n-k,u+1-c,f,?_⟩
      rw [Nat.cast_sub h]
      linarith [le_abs_self (u+1-c-((n:ℝ)-k)*rate)]

theorem blockDepth {P : ℕ → ℝ → Prop} (pair : pairedReturns P)
    (start : P 0 0) (rate : ℝ) (depth : ℕ) :
    ∃ j z, P j z ∧ (depth:ℝ)/2 ≤ |z-j*rate| := by
  induction depth with
  | zero => exact ⟨0,0,start,by simp⟩
  | succ n ih =>
    obtain ⟨k,c,h,b⟩ := ih
    obtain ⟨j,z,v,w⟩ := growBlock pair rate h
    exact ⟨j,z,v,by push_cast; linarith⟩

theorem prefixUnbounded {P : ℕ → ℝ → Prop} (pair : pairedReturns P)
    (start : P 0 0) (C : ℕ → ℝ)
    (occurs : ∀ j z, P j z → ∃ i, C (i+j) - C i = z)
    (rate bound : ℝ) : ∃ n : ℕ, bound < |C n - n*rate| := by
  obtain ⟨d,hd⟩ := exists_nat_gt (4*bound)
  obtain ⟨j,z,v,w⟩ := blockDepth pair start rate d
  obtain ⟨i,h⟩ := occurs j z v
  by_contra! bad
  have a := abs_le.mp (bad i)
  have b := abs_le.mp (bad (i+j))
  rw [Nat.cast_add] at b
  have t : |z-j*rate| ≤ 2*bound := abs_le.mpr (by constructor <;> linarith)
  linarith

/-- L i and R j count the nearest i symbols before and j symbols after
a distinguished site. The two completions have values h and h+1 there. -/
def crossing (L R : ℕ → ℝ) (h : ℝ) (k : ℕ) (c : ℝ) : Prop :=
  (k = 0 ∧ c = 0) ∨ ∃ i j : ℕ, k = i+1+j ∧
    (c = L i+h+R j ∨ c = L i+h+R j+1)

/-- A single occurrence of each crossing count in each tail suffices.
The return positions do not have to coincide or repeat periodically. -/
theorem crossingPairs {L R : ℕ → ℝ} {h : ℝ}
    (back : ∀ k c, crossing L R h k c → ∃ i, L (i+k) - L i = c)
    (ahead : ∀ k c, crossing L R h k c → ∃ j, R (j+k) - R j = c) :
    pairedReturns (crossing L R h) := by
  intro k c block
  obtain ⟨i,a⟩ := back k c block
  obtain ⟨j,b⟩ := ahead k c block
  refine ⟨i+k+1+j, by omega, L (i+k)+h+R j, ?_⟩
  intro v hv
  constructor
  · refine Or.inr ⟨i+k,j+k,by omega,?_⟩
    rcases hv with e|e
    · left; linarith
    · right; linarith
  · refine Or.inr ⟨i,j,by omega,?_⟩
    rcases hv with e|e
    · left; linarith
    · right; linarith

/-- Every observed sequence carrying the two completions inherits drift. -/
theorem crossingDrift {L R : ℕ → ℝ} {h : ℝ} (C : ℕ → ℝ)
    (back : ∀ k c, crossing L R h k c → ∃ i, L (i+k) - L i = c)
    (ahead : ∀ k c, crossing L R h k c → ∃ j, R (j+k) - R j = c)
    (seen : ∀ i j, ∀ v : ℝ, v = L i+h+R j ∨ v = L i+h+R j+1 →
      ∃ t, C (t+(i+1+j)) - C t = v)
    (rate bound : ℝ) : ∃ n : ℕ, bound < |C n - n*rate| := by
  refine prefixUnbounded (crossingPairs back ahead) (Or.inl ⟨rfl,rfl⟩)
    C ?_ rate bound
  intro k c block
  rcases block with ⟨rfl,rfl⟩ | ⟨i,j,rfl,hc⟩
  · exact ⟨0,by simp⟩
  · exact seen i j c hc

/-- Prefix counts for the parity of the power of two dividing the index. -/
def dyadic : ℕ → ℝ
  | 0 => 0
  | n+1 => (((n+1)/2 : ℕ) : ℝ) - dyadic ((n+1)/2)
termination_by n => n
decreasing_by omega

theorem halfCount (n : ℕ) : dyadic n = ((n/2 : ℕ) : ℝ) - dyadic (n/2) := by
  cases n with
  | zero => simp [dyadic]
  | succ n => rw [dyadic]

theorem binaryCount (n : ℕ) :
    dyadic (n+1) - dyadic n = 0 ∨ dyadic (n+1) - dyadic n = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [halfCount (n+1), halfCount n]
    by_cases h : (n+1)/2 = n/2
    · left; rw [h, sub_self]
    · have e : (n+1)/2 = n/2+1 := by omega
      rw [e, Nat.cast_add, Nat.cast_one]
      rcases ih (n/2) (by omega) with b|b
      · right; linarith
      · left; linarith

def alternate : ℕ → ℕ
  | 0 => 0
  | k+1 => 4 * alternate k + 1

theorem dyadicTwice (n : ℕ) : dyadic (2*n) = n - dyadic n := by
  rw [halfCount (2*n), show 2*n/2 = n by omega]

theorem alternatingError (k : ℕ) :
    3 * dyadic (alternate k) = (alternate k : ℝ) - k := by
  induction k with
  | zero => simp [alternate,dyadic]
  | succ k ih =>
    rw [alternate, halfCount (4*alternate k+1),
      show (4*alternate k+1)/2 = 2*alternate k by omega, dyadicTwice]
    push_cast
    linarith

theorem dyadicDrift (rate bound : ℝ) : ∃ n : ℕ, bound < |dyadic n - n*rate| := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3*bound)
  by_contra! bad
  have a := (abs_le.mp (bad (alternate k))).1
  have b := (abs_le.mp (bad (2*alternate k))).2
  rw [dyadicTwice] at b
  push_cast at b
  linarith [alternatingError k]

/-- Start with the repeating word 010, then interleave zeros and complement. -/
def cycleCount : ℕ → ℕ → ℝ
  | 0, n => (((n+1)/3 : ℕ) : ℝ)
  | k+1, n => ((n/2 : ℕ) : ℝ) - cycleCount k (n/2)

theorem cyclePeriod (k n : ℕ) :
    cycleCount k (n+3*2^k) = cycleCount k n + ((2^k : ℕ) : ℝ) := by
  induction k generalizing n with
  | zero =>
    simp only [cycleCount, pow_zero]
    rw [← Nat.cast_add]
    apply congrArg (fun j : ℕ => (j : ℝ))
    omega
  | succ k ih =>
    rw [cycleCount, cycleCount, pow_succ,
      show (n+3*(2^k*2))/2 = n/2+3*2^k by omega, ih]
    push_cast
    ring

theorem cycleAgreement (k n : ℕ) (hn : n < 5*2^k) :
    cycleCount k n = dyadic n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have : n ≤ 4 := by omega
    interval_cases n <;> norm_num [cycleCount, dyadic]
  | succ k ih =>
    rw [pow_succ] at hn
    rw [cycleCount, halfCount n, ih (n/2) (by omega)]

/-- A shift of length p divisible by three fails the prefix identity by 5p/3. -/
theorem cycleObstruction (p : ℕ) (hp : 0 < p) (div : 3 ∣ p) :
    ∃ n : ℕ, 3*n ≤ 2*p ∧ dyadic (p+n) ≠ dyadic p + dyadic n := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases he : p = 2*(p/2)
    · obtain ⟨n,b,d⟩ := ih (p/2) (by omega) (by omega) (by omega)
      refine ⟨2*n,by omega,?_⟩
      rw [he, ← mul_add, dyadicTwice, dyadicTwice, dyadicTwice, Nat.cast_add]
      intro e
      exact d (by linarith)
    · have e : dyadic (p+2) = dyadic (p+1) := by
        rw [halfCount (p+2), halfCount (p+1), show (p+2)/2 = (p+1)/2 by omega]
      by_cases a : dyadic (p+1) = dyadic p + dyadic 1
      · refine ⟨2,by omega,?_⟩
        rw [e,a]
        norm_num [dyadic]
      · exact ⟨1,by omega,a⟩

theorem cycleLimit (C : ℕ → ℝ) (p N : ℕ) (hp : 0 < p) (div : 3 ∣ p)
    (periodic : ∀ n, C (p+n) = C p + C n)
    (agrees : ∀ n, n ≤ N → C n = dyadic n) : 3*N < 5*p := by
  obtain ⟨n,h,d⟩ := cycleObstruction p hp div
  by_contra! b
  apply d
  rw [← agrees (p+n) (by omega), ← agrees p (by omega), ← agrees n (by omega), periodic]

def digit (n : ℕ) := dyadic n - dyadic (n-1)

theorem oddDigit (n : ℕ) (h : n%2 = 1) : digit n = 0 := by
  unfold digit
  rw [halfCount n, halfCount (n-1), show (n-1)/2 = n/2 by omega, sub_self]

theorem evenDigit (n : ℕ) (h : 0 < n) : digit (2*n) = 1 - digit n := by
  unfold digit
  rw [dyadicTwice, halfCount (2*n-1), show (2*n-1)/2 = n-1 by omega,
    Nat.cast_sub h, Nat.cast_one]
  ring

/-- Two disjoint pairs disagree under any shorter candidate period. -/
theorem twoConflicts (k p : ℕ) (hp : 0 < p) (div : 3 ∣ p) (small : p < 3*2^k) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ i+p ≠ j ∧ j+p ≤ 5*2^k ∧
      digit i ≠ digit (i+p) ∧ digit j ≠ digit (j+p) := by
  induction k generalizing p with
  | zero => simp only [pow_zero] at small; omega
  | succ k ih =>
    rw [pow_succ] at small ⊢
    by_cases e : p = 2*(p/2)
    · obtain ⟨i,j,a,b,c,d,f,g⟩ := ih (p/2) (by omega) (by omega) (by omega)
      refine ⟨2*i,2*j,by omega,by omega,by omega,by omega,?_,?_⟩
      · rw [e, ← mul_add, evenDigit i a, evenDigit (i+p/2) (by omega)]
        exact fun t => f (by linarith)
      · rw [e, ← mul_add, evenDigit j (by omega), evenDigit (j+p/2) (by omega)]
        exact fun t => g (by linarith)
    · refine ⟨2,6,by omega,by omega,by omega,by omega,?_,?_⟩
      · rw [oddDigit (2+p) (by omega)]
        norm_num [digit,dyadic]
      · rw [oddDigit (6+p) (by omega)]
        norm_num [digit,dyadic]

theorem oneErrorLimit (k p : ℕ) (hp : 0 < p) (div : 3 ∣ p)
    (out : ℕ → ℝ) (periodic : ∀ n, 0 < n → out (n+p) = out n)
    (bad : ℕ) (agrees : ∀ n, 0 < n → n ≤ 5*2^k → n ≠ bad → out n = digit n) :
    3*2^k ≤ p := by
  by_contra! small
  obtain ⟨i,j,a,b,c,d,f,g⟩ := twoConflicts k p hp div small
  have hit (n : ℕ) (u : 0 < n) (v : n+p ≤ 5*2^k) (h : digit n ≠ digit (n+p)) :
      n = bad ∨ n+p = bad := by
    by_contra! miss
    apply h
    rw [← agrees n u (by omega) miss.1, ← agrees (n+p) (by omega) v miss.2, periodic n u]
  have l := hit i a (by omega) f
  have r := hit j (by omega) d g
  omega

/-- Doubling both probes preserves disagreement of their bits. -/
theorem scaledConflict (k a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (d : digit a ≠ digit b) : digit (2^k*a) ≠ digit (2^k*b) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [pow_succ', mul_assoc, mul_assoc, evenDigit _ (by positivity),
      evenDigit _ (by positivity)]
    exact fun e => ih (by linarith)

/-- Cover every odd multiple of three by a difference between two short grids. -/
theorem gridWitness (k K t r : ℕ) (pos : 0 < K) (res : r = 3 ∨ r = 9) :
    ∃ i j : ℕ, i < K ∧
      2^k*(12*i+2) + 2^k*(12*t+r) = 2^k*(12*K*j+(r+2)) ∧
      digit (2^k*(12*i+2)) ≠ digit (2^k*(12*K*j+(r+2))) := by
  have cover : ∃ i j : ℕ, i < K ∧ t+i = K*j := by
    have m := Nat.mod_lt t pos
    have e := Nat.mod_add_div t K
    by_cases h : t%K = 0
    · exact ⟨0,t/K,pos,by omega⟩
    · refine ⟨K-t%K,t/K+1,by omega,?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      omega
  obtain ⟨i,j,hi,e⟩ := cover
  refine ⟨i,j,hi,?_,?_⟩
  · rw [← mul_add, mul_assoc 12 K j, ← e]
    ring
  · apply scaledConflict k _ _ (by omega) (by omega)
    rw [show 12*i+2 = 2*(6*i+1) by omega, evenDigit _ (by omega),
      oddDigit (6*i+1) (by omega), oddDigit (12*K*j+(r+2)) (by
        rw [mul_assoc 12 K j]
        omega)]
    norm_num

/-- A long wait can reduce the number of observations to two. -/
theorem commonShift {p L : ℕ} (hp : p ∣ L) (hl : 0 < L)
    (out : ℕ → ℝ) (per : ∀ i, 0 < i → out (i+p) = out i) :
    out L ≠ digit L ∨ out (2*L) ≠ digit (2*L) := by
  have repeatP (n : ℕ) : out (L+p*n) = out L := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, ← add_assoc, per _ (by omega), ih]
  obtain ⟨n,h⟩ := hp
  have e := repeatP n
  rw [← h, ← two_mul] at e
  by_contra! m
  rw [evenDigit L hl] at m
  rcases binaryCount (L-1) with b|b <;>
    rw [Nat.sub_add_cancel hl] at b <;> unfold digit at m <;> linarith

/-- Distinct delays visible through a periodic binary sampling mask.
Encode each delay by two active residues and the carry from their sum. -/
theorem maskCapacity (A D : Finset ℕ) (h T : ℕ)
    (hits : ∀ d ∈ D, ∃ x : ℕ, x+d ≤ T ∧ x%h ∈ A ∧ (x+d)%h ∈ A) :
    D.card ≤ A.card * A.card * (T/h+1) := by
  let decode : (ℕ × ℕ) × ℕ → ℕ := fun z => z.1.2 + h*z.2 - z.1.1
  have cover : D ⊆ ((A ×ˢ A) ×ˢ range (T/h+1)).image decode := by
    intro d hd
    obtain ⟨x,t,u,v⟩ := hits d hd
    have b : (x%h+d)/h ≤ T/h :=
      Nat.div_le_div_right (le_trans (Nat.add_le_add_right (Nat.mod_le x h) d) t)
    refine mem_image.mpr ⟨((x%h,(x+d)%h),(x%h+d)/h),
      mem_product.mpr ⟨mem_product.mpr ⟨u,v⟩,mem_range.mpr (by dsimp; omega)⟩,?_⟩
    change (x+d)%h + h*((x%h+d)/h) - x%h = d
    have eq := Nat.mod_add_div (x%h+d) h
    rw [Nat.mod_add_mod] at eq
    omega
  calc
    D.card ≤ _ := card_le_card cover
    _ ≤ ((A ×ˢ A) ×ˢ range (T/h+1)).card := card_image_le
    _ = _ := by simp [card_product]

/-- Reading at residue zero catches periods divisible by the mask cycle. -/
theorem zeroResiduePair (k t : ℕ) :
    digit (2^k*2) ≠ digit (2^k*2 + 2^k*(2*t+1)) := by
  rw [← mul_add]
  apply scaledConflict k _ _ (by omega) (by omega)
  rw [oddDigit (2+(2*t+1)) (by omega)]
  norm_num [digit,dyadic]

end
end DeepThought.PhaseEcho
