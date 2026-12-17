import ObserverSeries

noncomputable section
namespace DeepThought.ObserverNoiseless
open Real

abbrev Code := ℕ → Bool
def shift (b : Code) : Code := fun n => b (n+1)
def digit (x : Bool) : ℝ := if x then 1 else -1
def term (b : Code) (t : ℝ) (n : ℕ) :=
  (1/4:ℝ)^n * (digit (b n) * sin (2^n*t))
def hidden (b : Code) (t : ℝ) := ∑' n, term b t n
def signal (b : Code) (t : ℝ) := sin t * (2 + hidden b t)

theorem bounded (b : Code) (t : ℝ) :
    Summable (term b t) ∧ |hidden b t| ≤ 4/3 := by
  have hg : HasSum (fun n : ℕ => (1/4:ℝ)^n) (4/3) := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) using 1
    norm_num
  apply ObserverSeries.major hg
  intro n
  have hd : |digit (b n)| = 1 := by unfold digit; split <;> norm_num
  rw [term, Real.norm_eq_abs, abs_mul, abs_mul, hd, one_mul,
      abs_of_nonneg (show 0 ≤ (1/4:ℝ)^n by positivity)]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

theorem record (b : Code) (t : ℝ) :
    (0 < signal b t ↔ 0 < sin t) ∧ (signal b t = 0 ↔ sin t = 0) := by
  have pos : 0 < 2 + hidden b t := by linarith [(abs_le.mp (bounded b t).2).1]
  simp [signal, pos.ne', mul_pos_iff_of_pos_right pos]

theorem splitSeries (b : Code) (t : ℝ) :
    hidden b t = digit (b 0)*sin t + (1/4)*hidden (shift b) (2*t) := by
  unfold hidden
  rw [(bounded b t).1.tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp [term]
  · apply tsum_congr
    intro n
    simp only [term, shift, pow_succ, mul_assoc]
    ring

theorem vanishes (b : Code) (t : ℝ) (h : sin t = 0) : hidden b t = 0 := by
  have hz (n : ℕ) : sin (2^n*t) = 0 := by
    induction n with
    | zero => simpa using h
    | succ n ih => rw [pow_succ', mul_assoc, sin_two_mul, ih]; ring
  simp [hidden, term, hz]

theorem headDigit (b : Code) : hidden b (π/2) = digit (b 0) := by
  rw [splitSeries, sin_pi_div_two, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    vanishes _ _ sin_pi]
  ring

theorem injective : Function.Injective signal := by
  intro b c eq
  have hh : hidden b = hidden c := by
    funext t
    by_cases h : sin t = 0
    · rw [vanishes b t h, vanishes c t h]
    · exact add_left_cancel (mul_left_cancel₀ h (congrFun eq t))
  suffices ∀ (n : ℕ) (u v : Code), hidden u = hidden v → u n = v n by
    exact funext fun n => this n b c hh
  intro n
  induction n with
  | zero =>
    intro u v huv
    have a := congrFun huv (π/2)
    rw [headDigit, headDigit] at a
    cases hu : u 0 <;> cases hv : v 0 <;> simp_all [digit] <;> norm_num at a
  | succ n ih =>
    intro u v huv
    apply ih (shift u) (shift v)
    funext t
    have a := congrFun huv (t/2)
    have d := congrFun huv (π/2)
    rw [headDigit, headDigit] at d
    rw [splitSeries, splitSeries v, d, show 2*(t/2) = t by ring] at a
    linarith

def sample : ℕ → ℝ
  | 0 => π/2
  | n+1 => sample n / 2

theorem samplePos (n : ℕ) : 0 < sin (sample n) := by
  have h : 0 < sample n ∧ sample n < π := by
    induction n with
    | zero => simp only [sample]; constructor <;> linarith [Real.pi_pos]
    | succ n ih => rw [sample]; constructor <;> linarith
  exact sin_pos_of_pos_of_lt_pi h.1 h.2

-- All higher harmonics vanish at this time. The reference can
-- complete the already recovered prefix with any suffix.
theorem isolated (n : ℕ) (b c : Code) (agree : ∀ i < n, b i = c i) :
    hidden b (sample n) - hidden c (sample n) =
      (1/4:ℝ)^n * (digit (b n) - digit (c n)) := by
  induction n generalizing b c with
  | zero => simp [sample, headDigit]
  | succ n ih =>
    have a := ih (shift b) (shift c) (fun i hi => agree (i+1) (by omega))
    unfold shift at a
    rw [sample, splitSeries, splitSeries c, agree 0 (by omega),
      show 2*(sample n/2) = sample n by ring, pow_succ]
    unfold shift
    linarith

theorem contrast (n : ℕ) (b c : Code) (agree : ∀ i < n, b i = c i) :
    signal b (sample n) - signal c (sample n) =
      sin (sample n) * ((1/4:ℝ)^n * (digit (b n) - digit (c n))) := by
  unfold signal
  rw [← isolated n b c agree]
  ring

theorem prefixBound (n : ℕ) (b c : Code) (agree : ∀ i < n, b i = c i) (t : ℝ) :
    |hidden b t - hidden c t| ≤ (1/4:ℝ)^n * (8/3) := by
  induction n generalizing b c t with
  | zero =>
    rw [pow_zero, one_mul]
    exact (abs_sub _ _).trans (by linarith [(bounded b t).2, (bounded c t).2])
  | succ n ih =>
    rw [splitSeries, splitSeries c, agree 0 (by omega), add_sub_add_left_eq_sub,
        ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/4), pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ih (shift b) (shift c) (fun i hi => agree (i+1) (by omega)) _) (by norm_num)

theorem uniform (n : ℕ) (b c : Code) (agree : ∀ i < n, b i = c i) (t : ℝ) :
    |signal b t - signal c t| ≤ (1/4:ℝ)^n * (8/3) := by
  unfold signal
  rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one t)).trans
    (prefixBound n b c agree t)

end DeepThought.ObserverNoiseless
