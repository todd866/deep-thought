import PrecisionFloor

namespace DeepThought.HarmonicInverse
open Real Finset
noncomputable section

theorem forceGap (a b c d : ℝ) (hc : |c| ≤ 2) :
    |c*sin a - d*sin b| ≤ 2*|a-b| + |c-d| := by
  rw [show c*sin a - d*sin b = c*(sin a-sin b) + (c-d)*sin b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hc (abs_sin_sub_sin_le a b) (abs_nonneg _) (by norm_num))
    (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one b))

/-- H bounds the running angular RMS gap divided by time, V the initial speed gap.
R bounds the nonlinear correction in speed units. -/
theorem correction {t H V R : ℝ} (ht : 0 ≤ t) (half : t ≤ 1/2) (p : 0 ≤ H)
    (h : H ≤ V + t^2/2*H) (r : R ≤ t^2/2*H) : R ≤ V/7 := by
  have a : t^2/2 ≤ 1/8 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right a p]

theorem inverseBound {E V R : ℝ} (h : V ≤ E + R) (r : R ≤ V/7) :
    V ≤ 7/6*E := by linarith

theorem iterateBound (E B : ℝ) (e : ℕ → ℝ) (start : e 0 ≤ B)
    (step : ∀ j, e (j+1) ≤ E + e j / 7) (j : ℕ) :
    e j ≤ B*(1/7:ℝ)^j + (7/6)*E*(1-(1/7:ℝ)^j) := by
  induction j with
  | zero => simpa using start
  | succ j ih =>
    rw [pow_succ]
    linarith [step j]

theorem sineRow (x θ : ℝ) :
    sin (x-θ) + sin (x+θ) = 2*cos θ*sin x := by
  rw [sin_sub, sin_add]
  ring

/-- A unit window with this neighbour recurrence has first correlation cos θ. -/
theorem firstCorrelation (n : ℕ) (w : ℕ → ℝ) (θ : ℝ)
    (left : w 0 = 0) (right : w (n+1) = 0)
    (norm : ∑ j ∈ range n, (w (j+1))^2 = 1)
    (row : ∀ j, w j + w (j+2) = 2*cos θ*w (j+1)) :
    ∑ j ∈ range n, w (j+1) * w (j+2) = cos θ := by
  have shift := sum_range_succ (fun j => w j * w (j+1)) n
  rw [sum_range_succ' (fun j => w j * w (j+1)) n] at shift
  simp only [left,right,zero_mul,mul_zero,add_zero] at shift
  have eq : ∑ j ∈ range n, (w j*w (j+1) + w (j+1)*w (j+2)) =
      ∑ j ∈ range n, 2*cos θ*(w (j+1))^2 := by
    apply sum_congr rfl
    intro j _
    linear_combination w (j+1) * row j
  rw [sum_add_distrib, ← mul_sum, norm, mul_one, ← shift] at eq
  linarith

end
end DeepThought.HarmonicInverse
