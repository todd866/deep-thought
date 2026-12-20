import PhaseWordFlow

namespace DeepThought.PhaseOrbitLaw
open DeepThought.PhaseWordFlow
noncomputable section

def digit (b : Bool) : ℝ := if b then 1 else -1
def series (u : ℕ → Bool) : ℝ := ∑' k : ℕ, (1/4:ℝ)^k * digit (u k)

theorem unit (b : Bool) : |digit b| = 1 := by cases b <;> norm_num [digit]

theorem summable (u : ℕ → Bool) :
    Summable (fun k : ℕ => (1/4:ℝ)^k * digit (u k)) := by
  apply Summable.of_norm
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,unit,mul_one]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem bound (u : ℕ → Bool) : |series u| ≤ 4/3 := by
  unfold series
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_tsum_le_tsum_norm (summable u).norm)
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,unit,mul_one]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem peel (u : ℕ → Bool) :
    series u = digit (u 0) + (1/4)*series (fun k => u (k+1)) := by
  unfold series
  rw [(summable u).tsum_eq_zero_add,← tsum_mul_left]
  simp only [pow_zero,one_mul,pow_succ']
  simp only [mul_assoc]

def ahead (w : Word) (n : ℤ) := series (fun k => w (n+k))
def past (w : Word) (n : ℤ) := series (fun k => w (n-k))
def position (w : Word) (n : ℤ) := ahead w n + past w n - digit (w n)

theorem futureStep (w : Word) (n : ℤ) :
    ahead w n = digit (w n) + (1/4)*ahead w (n+1) := by
  unfold ahead
  rw [peel]
  simp [add_comm,add_left_comm]

theorem pastStep (w : Word) (n : ℤ) :
    past w n = digit (w n) + (1/4)*past w (n-1) := by
  unfold past
  rw [peel]
  simp [sub_eq_add_neg,add_comm,add_left_comm]

theorem margin (w : Word) (n : ℤ) : |position w n - digit (w n)| ≤ 2/3 := by
  have a : |ahead w (n+1)| ≤ 4/3 := bound _
  have b : |past w (n-1)| ≤ 4/3 := bound _
  rw [position,futureStep,pastStep,abs_le]
  constructor <;> linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2]

theorem bounded (w : Word) (n : ℤ) : |position w n| ≤ 5/3 := by
  have h := abs_le.mp (margin w n)
  rw [abs_le]
  have t := abs_le.mp (le_of_eq (unit (w n)))
  constructor <;> linarith

def clip (x : ℝ) := max (-1) (min 1 (3*x))
def kick (x : ℝ) := (17*x - 15*clip x)/4
def bit (x : ℝ) := decide (0 < x)

theorem saturated (w : Word) (n : ℤ) :
    clip (position w n) = digit (w n) ∧ bit (position w n) = w n := by
  have h := abs_le.mp (margin w n)
  cases b : w n
  · simp [b,digit] at h
    have e : 3 * position w n ≤ -1 := by linarith
    rw [clip,min_eq_right (by linarith),max_eq_left e]
    simp [bit,digit,show ¬ 0 < position w n by linarith]
  · simp [b,digit] at h
    have e : 1 ≤ 3 * position w n := by linarith
    rw [clip,min_eq_left e,max_eq_right (by norm_num)]
    simp [bit,digit,show 0 < position w n by linarith]

theorem recurrence (w : Word) (n : ℤ) :
    position w (n+1) = kick (position w n) - position w (n-1) := by
  have a := futureStep w (n-1)
  have b := pastStep w (n+1)
  rw [sub_add_cancel] at a
  rw [add_sub_cancel_right] at b
  rw [kick,(saturated w n).1]
  unfold position
  linarith [futureStep w n,pastStep w n]

end
end DeepThought.PhaseOrbitLaw
