import ObserverEdge

noncomputable section
namespace DeepThought.ObserverCalibration

def base (r : ℝ) := (r-1/2)/(2*r)
def rate (r z : ℝ) := max 0 (min 1 (base r + z/(2*r)))

theorem likelihood (r z : ℝ) (hr : 1/2 < r) :
    rate r z ^ 2 / base r + (1-rate r z)^2 / (1-base r) ≤
      1 + z^2/(r^2-1/4) := by
  have h : 0 < r := by linarith
  have hp : 0 < base r := div_pos (by linarith) (by positivity)
  have hn : 0 < 1 - base r := by
    unfold base
    field_simp
    linarith
  have hd : 0 < r^2-1/4 := by nlinarith
  have step : (rate r z - base r)^2 ≤ (z/(2*r))^2 := by
    unfold rate
    rcases le_total (base r + z/(2*r)) 0 with a|a
    · rw [max_eq_left (min_le_of_right_le a)]
      nlinarith
    rw [max_eq_right (le_min (by norm_num) a)]
    rcases le_total (base r + z/(2*r)) 1 with b|b
    · rw [min_eq_right b]
      simp
    rw [min_eq_left b]
    nlinarith
  calc
    _ = 1 + (rate r z - base r)^2 / (base r*(1-base r)) := by field_simp; ring
    _ ≤ 1 + (z/(2*r))^2 / (base r*(1-base r)) := by gcongr
    _ = _ := by
      have id : (2*r)^2 * (base r*(1-base r)) = r^2-1/4 := by
        unfold base
        field_simp
        ring
      rw [div_pow, div_div, id]

theorem positive (r z : ℝ) (hr : 1/2 ≤ r) (hz : 0 ≤ z) (hu : z ≤ 1) :
    rate r z = base r + z/(2*r) := by
  have h : 0 < r := by linarith
  have a : 0 ≤ base r + z/(2*r) :=
    add_nonneg (div_nonneg (by linarith) (by positivity)) (by positivity)
  have b : base r + z/(2*r) ≤ 1 := by unfold base; field_simp; linarith
  rw [rate, min_eq_right b, max_eq_right a]

-- A variance bound for a one-sided rate test at p + h/2.
theorem separation (p h q : ℝ) (hp : 0 ≤ p) (hh : 0 < h) (hq : p+h ≤ q) :
    q / (q-(p+h/2))^2 ≤ 4*(p+h)/h^2 := by
  have pos : 0 < q-(p+h/2) := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have id : 4*(p+h)*(q-(p+h/2))^2 - q*h^2 =
      (q-p-h)*(4*(p+h)*(q-p-h)+4*p*h+3*h^2) := by ring
  have z : 0 ≤ q-p-h := by linarith
  exact sub_nonneg.mp (id.symm ▸ (by positivity :
    0 ≤ (q-p-h)*(4*(p+h)*(q-p-h)+4*p*h+3*h^2)))

end DeepThought.ObserverCalibration
