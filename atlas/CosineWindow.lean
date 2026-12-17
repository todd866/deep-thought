import Mathlib.Tactic.LinearCombination
import PulseNoise
import Mathlib.Analysis.Complex.Trigonometric

namespace DeepThought.CosineWindow
open PulseNoise Real
noncomputable section

def wave (k t : ℝ) := cos (√k * t)
def plus (t : ℝ) := (wave 1 t - wave 4 t)/3
def minusAmp (t : ℝ) := (wave 2 t - wave 5 t)/3

theorem coarse (k t : ℝ) (hk : 0 ≤ k) (ku : k ≤ 5)
    (ht : 0 ≤ t) (tu : t ≤ 1/20) :
    |wave k t - (1 - k*t^2/2)| ≤ (k/400)^2*(5/96) := by
  have sq : (√k * t)^2 = k*t^2 := by rw [mul_pow, Real.sq_sqrt hk]
  have b : k*t^2 ≤ k/400 := by
    nlinarith [mul_le_mul_of_nonneg_left (show t^2 ≤ 1/400 by nlinarith) hk]
  have h : |√k * t| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have e := Real.cos_bound h
  rw [abs_of_nonneg (show 0 ≤ √k * t by positivity), show (√k*t)^4 = ((√k*t)^2)^2 by ring, sq] at e
  exact e.trans (by gcongr)

theorem early_gap (t : ℝ) (ht : 0 ≤ t) (tu : t ≤ 1/20) :
    |plus t ^ 2 - minusAmp t ^ 2| ≤ 2*(1/100000000) := by
  obtain ⟨a,b⟩ := abs_le.mp (coarse 1 t (by norm_num) (by norm_num) ht tu)
  obtain ⟨c,d⟩ := abs_le.mp (coarse 4 t (by norm_num) (by norm_num) ht tu)
  obtain ⟨e,f⟩ := abs_le.mp (coarse 2 t (by norm_num) (by norm_num) ht tu)
  obtain ⟨g,h⟩ := abs_le.mp (coarse 5 t (by norm_num) (by norm_num) ht tu)
  have t2 : t^2 ≤ 1/400 := by nlinarith
  have diff : |plus t - minusAmp t| ≤ 1/200000 := by
    unfold plus minusAmp
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have add : |plus t + minusAmp t| ≤ 3/1000 := by
    unfold plus minusAmp
    exact abs_le.mpr ⟨by linarith [sq_nonneg t], by linarith⟩
  rw [sq_sub_sq, abs_mul]
  exact (mul_le_mul add diff (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem fine (k : ℝ) (hk : 0 ≤ k) (ku : k ≤ 5) :
    |wave k (1/10) - (1 - 2*(k/400)*(1-k/2400)^2)| ≤ 1/500000 := by
  let x := √k / 20
  have sq : x^2 = k/400 := by unfold x; rw [div_pow, Real.sq_sqrt hk]; ring
  have hx : |x| ≤ 1/8 := by rw [abs_of_nonneg (by unfold x; positivity)]; nlinarith
  let y := x - x^3/6
  have err : |sin x - y| ≤ (1/8:ℝ)^5/100 :=
    (Real.sin_bound (show |x| ≤ 1 by linarith)).trans (by gcongr)
  have sum : |sin x + y| ≤ 3 := by
    obtain ⟨a,b⟩ := abs_le.mp err
    exact abs_le.mpr ⟨by linarith [neg_one_le_sin x], by linarith [sin_le_one x]⟩
  have ys : y^2 = k/400*(1-k/2400)^2 := by
    rw [show y = x*(1-k/2400) by unfold y; linear_combination -x/6 * sq, mul_pow, sq]
  unfold wave
  rw [show √k * (1/10) = 2*x by unfold x; ring, cos_two_mul_eq_one_sub,
    show 1 - 2*sin x ^ 2 - (1 - 2*(k/400)*(1-k/2400)^2) =
      -2*((sin x + y)*(sin x - y)) by linear_combination -2 * ys,
    abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul sum err (abs_nonneg _) (by norm_num))
    (abs_nonneg _)).trans (by norm_num)

theorem late_gap :
    2*(1/100000000) < |plus (1/10) ^ 2 - minusAmp (1/10) ^ 2| := by
  obtain ⟨a,b⟩ := abs_le.mp (fine 1 (by norm_num) (by norm_num))
  obtain ⟨c,d⟩ := abs_le.mp (fine 4 (by norm_num) (by norm_num))
  obtain ⟨e,f⟩ := abs_le.mp (fine 2 (by norm_num) (by norm_num))
  obtain ⟨g,h⟩ := abs_le.mp (fine 5 (by norm_num) (by norm_num))
  have diff : 1/200000 ≤ plus (1/10) - minusAmp (1/10) := by
    unfold plus minusAmp
    linarith
  have add : 9/1000 ≤ plus (1/10) + minusAmp (1/10) := by
    unfold plus minusAmp
    linarith
  rw [sq_sub_sq]
  apply lt_of_lt_of_le _ (le_abs_self _)
  exact lt_of_lt_of_le (by norm_num : (2:ℝ)*(1/100000000) < 9/1000*(1/200000))
    (mul_le_mul add diff (by norm_num) (by linarith))

theorem early_record {ι : Type*} (t : ι → ℝ) (window : ∀ i, 0 ≤ t i ∧ t i ≤ 1/20) :
    Ambiguous (fun i => plus (t i)^2) (fun i => minusAmp (t i)^2) (1/100000000) :=
  (midpoint _ _ _).mpr fun i => early_gap _ (window i).1 (window i).2

theorem later_record {ι : Type*} (t : ι → ℝ) (i : ι) (sample : t i = 1/10) :
    ¬ Ambiguous (fun j => plus (t j)^2) (fun j => minusAmp (t j)^2) (1/100000000) := by
  intro h
  have gap := (midpoint _ _ _).mp h i
  rw [sample] at gap
  exact late_gap.not_ge gap

end
end DeepThought.CosineWindow
