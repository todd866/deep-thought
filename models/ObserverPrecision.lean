import ObserverBinary

noncomputable section
namespace DeepThought.ObserverPrecision
open ObserverCube Real

theorem speed (b : Code) (t s : ℝ) :
    |signal b t - signal b s| ≤ 16/3 * |t-s| := by
  have geom2 : HasSum (fun n : ℕ => (1/2:ℝ)^n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
    norm_num
  have h := ObserverSeries.major (f := fun n => term b t n - term b s n)
    (geom2.mul_right |t-s|) (by
      intro n
      have hd : |digit (b n)| ≤ 1 := abs_le.mpr (b n).property
      simp only [term, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_nonneg (show 0 ≤ (1/4:ℝ)^n by positivity)]
      have a := abs_sin_sub_sin_le ((2:ℝ)^n*t) ((2:ℝ)^n*s)
      rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ (2:ℝ)^n by positivity)] at a
      have c := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) hd).trans a)
        (show 0 ≤ (1/4:ℝ)^n by positivity)
      rw [← mul_assoc _ ((2:ℝ)^n) |t-s|, ← mul_pow, show (1/4:ℝ)*2 = 1/2 by norm_num] at c
      exact c)
  have diff : |hidden b t - hidden b s| ≤ 2*|t-s| := by
    unfold ObserverCube.hidden
    rw [← (bounded b t).1.tsum_sub (bounded b s).1]
    exact h.2
  unfold signal
  rw [show sin t*(2+hidden b t)-sin s*(2+hidden b s) =
    sin t*(hidden b t-hidden b s)+(sin t-sin s)*(2+hidden b s) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have m : |2+hidden b s| ≤ 10/3 := by
    have z := abs_le.mp (bounded b s).2
    rw [abs_le]; constructor <;> linarith
  linarith [mul_le_of_le_one_left (abs_nonneg (hidden b t-hidden b s)) (abs_sin_le_one t),
    mul_le_mul (abs_sin_sub_sin_le t s) m (abs_nonneg _) (abs_nonneg _)]

theorem comparison (b : Code) (t s h H E : ℝ)
    (timeErr : |t-s| ≤ E/2048) (levelErr : |h-H| ≤ E/1024) :
    |(signal b t-h) - (signal b s-H)| ≤ E/256 := by
  rw [sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  linarith [speed b t s, abs_nonneg (t-s)]

theorem halve (x mid radius noise : ℝ)
    (near : |x-mid| ≤ radius+noise) :
    (mid-noise ≤ x → |x-(mid+radius/2)| ≤ radius/2+noise) ∧
    (x ≤ mid+noise → |x-(mid-radius/2)| ≤ radius/2+noise) := by
  rw [abs_le] at near
  constructor <;> intro h <;> rw [abs_le] <;> constructor <;> linarith

-- Two admissible signals with only the carrier coefficient changed.
def single (a t : ℝ) := sin t * (2 + a * sin t)

theorem mask (a t h : ℝ) (ha : 0 ≤ a) :
    |a * sin t ^ 2| ≤ a ∧
    single a t - (h + a * sin t ^ 2) = single (-a) t - (h - a * sin t ^ 2) := by
  constructor
  · rw [abs_mul, abs_of_nonneg ha, abs_of_nonneg (sq_nonneg _)]
    apply mul_le_of_le_one_right ha
    nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]
  · unfold single; ring

theorem incompatible (a y ε : ℝ) (h : ε < a) :
    ¬ (|single a (π/2) - y| ≤ ε ∧ |single (-a) (π/2) - y| ≤ ε) := by
  simp only [single, sin_pi_div_two, one_mul, mul_one, abs_le]
  rintro ⟨⟨_,u⟩,⟨v,_⟩⟩
  linarith

end DeepThought.ObserverPrecision
