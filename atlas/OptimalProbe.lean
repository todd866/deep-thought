import MixedProbe

namespace DeepThought.OptimalProbe
open Real MixedProbe ContinuousPulse CosineWindow
noncomputable section

def value (a b c d : ℝ) := 2*a*c*d + b*d^2
def peak (a b : ℝ) := (|b| + √(b^2 + 4*a^2))/2

theorem peak_equation (a b : ℝ) :
    peak a b ^ 2 = |b| * peak a b + a^2 := by
  unfold peak
  nlinarith only [sq_abs b, Real.sq_sqrt (show 0 ≤ b^2 + 4*a^2 by positivity)]

theorem peak_nonneg (a b : ℝ) : 0 ≤ peak a b := by unfold peak; positivity

theorem zero_peak (a b : ℝ) (h : peak a b = 0) : a = 0 ∧ b = 0 := by
  have e := peak_equation a b
  rw [h] at e
  unfold peak at h
  exact ⟨by nlinarith, abs_eq_zero.mp (by linarith [abs_nonneg b, Real.sqrt_nonneg (b^2 + 4*a^2)])⟩

theorem ceiling (a b c d : ℝ) (unit : c^2+d^2 = 1) :
    |value a b c d| ≤ peak a b := by
  rcases (peak_nonneg a b).eq_or_lt with z|p
  · obtain ⟨rfl,rfl⟩ := zero_peak a b z.symm
    simp [value,peak]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg d),abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_of_mul_le_mul_left _ p
  have e : (peak a b * |c| - |a| * |d|)^2 =
      peak a b * (peak a b - (2*|a| * |c| * |d| + |b| * d^2)) := by
    calc
      _ = peak a b ^ 2 * (c^2+d^2) - (peak a b ^ 2 - a^2)*d^2 -
          2*peak a b*|c| * |a| * |d| := by
            rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs,sq_abs]
            ring
      _ = _ := by rw [unit,peak_equation]; linear_combination -1 * peak_equation a b
  nlinarith only [e,sq_nonneg (peak a b * |c| - |a| * |d|)]

theorem witness (a b : ℝ) : ∃ c d, c^2+d^2 = 1 ∧ |value a b c d| = peak a b := by
  rcases (peak_nonneg a b).eq_or_lt with z|p
  · obtain ⟨rfl,rfl⟩ := zero_peak a b z.symm
    exact ⟨1,0,by norm_num,by simp [value,peak]⟩
  let L := peak a b
  let n := √(a^2 + L^2)
  have hL : 0 < L := p
  have hn : 0 < n := by unfold n; positivity
  have ns : n^2 = a^2 + L^2 := Real.sq_sqrt (by positivity)
  have unit : (a/n)^2+(L/n)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,← ns,div_self (by positivity)]
  have eq : value a |b| (a/n) (L/n) = L := by
    have E : L^2 = |b| * L + a^2 := peak_equation a b
    unfold value
    field_simp
    rw [ns]
    nlinarith only [E]
  rcases le_total 0 b with h|h
  · rw [abs_of_nonneg h] at eq
    exact ⟨a/n,L/n,unit,by rw [eq,abs_of_pos hL]⟩
  · rw [abs_of_nonpos h] at eq
    refine ⟨-(a/n),L/n,by rw [neg_sq]; exact unit,?_⟩
    rw [show value a b (-(a/n)) (L/n) = -value a (-b) (a/n) (L/n) by unfold value; ring,
      eq,abs_neg,abs_of_pos hL]

theorem pure_optimal (a b : ℝ) : |value a b 0 1| = peak a b ↔ a = 0 := by
  simp only [value,mul_zero,one_pow,mul_one,zero_add]
  constructor
  · intro h
    have e := peak_equation a b
    rw [← h] at e
    nlinarith
  · rintro rfl
    simp [peak,Real.sqrt_sq_eq_abs]

def cross (t : ℝ) := common t * (plus t + minusAmp t)
def direct (t : ℝ) := plus t ^ 2 - minusAmp t ^ 2

theorem sample_value (t c d : ℝ) :
    intensity (mp c d) 0 t - intensity (mm c d) 0 t = value (cross t) (direct t) c d := by
  rw [gap]
  unfold value cross direct
  ring

theorem distinguishable (t ε : ℝ) :
    (∃ c d : ℝ, c^2+d^2 = 1 ∧
      2*ε < |intensity (mp c d) 0 t - intensity (mm c d) 0 t|) ↔
    2*ε < peak (cross t) (direct t) := by
  constructor
  · rintro ⟨c,d,u,h⟩
    rw [sample_value] at h
    exact h.trans_le (ceiling _ _ _ _ u)
  · intro h
    obtain ⟨c,d,u,e⟩ := witness (cross t) (direct t)
    exact ⟨c,d,u,by rw [sample_value,e]; exact h⟩

end
end DeepThought.OptimalProbe
