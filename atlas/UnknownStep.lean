import Mathlib
namespace DeepThought.UnknownStep
open Real
noncomputable section

def wave (a z w : ℝ) (n : ℕ) := z * cos (n*a) + w * sin (n*a)
def Law (x : ℕ → ℝ) (c : ℝ) := ∀ n, x (n+2) + x n = 2*c*x (n+1)

theorem recurrence (a z w : ℝ) : Law (wave a z w) (cos a) := by
  intro n
  unfold wave
  push_cast
  rw [show ((n:ℝ)+2)*a = ((n:ℝ)+1)*a + a by ring,
      show (n:ℝ)*a = ((n:ℝ)+1)*a - a by ring]
  rw [cos_add, sin_add, cos_sub, sin_sub]
  ring

theorem reflection (a z w : ℝ) : wave (-a) z (-w) = wave a z w := by
  funext n
  simp [wave]

def fit (x : ℕ → ℝ) :=
  (x 1 * (x 0 + x 2) + x 2 * (x 1 + x 3)) / (2*(x 1 ^ 2 + x 2 ^ 2))

theorem unique (x y : ℕ → ℝ) (c : ℝ) (hx : Law x c) (hy : Law y c)
    (h : x 0 = y 0) (k : x 1 = y 1) : x = y := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => exact h
  | one => exact k
  | more n ih ik =>
    have t := hx n
    rw [ih,ik] at t
    linarith [hy n]

theorem silent {x : ℕ → ℝ} {c : ℝ} (h : Law x c) (a : x 1 = 0) (b : x 2 = 0) :
    x = fun _ => 0 := by
  apply unique x _ c h (by intro n; simp)
  · have k := h 0
    norm_num [a,b] at k
    exact k
  · exact a

theorem calibrated {x : ℕ → ℝ} {c : ℝ} (h : Law x c) (live : x ≠ fun _ => 0) :
    fit x = c := by
  have pos : 0 < x 1 ^ 2 + x 2 ^ 2 := by
    by_cases a : x 1 = 0
    · have b : x 2 ≠ 0 := fun b => live (silent h a b)
      positivity
    · positivity
  have t := h 0
  have u := h 1
  norm_num at t u
  unfold fit
  rw [add_comm (x 0),add_comm (x 1) (x 3),t,u]
  apply (div_eq_iff (by positivity : (2:ℝ)*(x 1 ^ 2 + x 2 ^ 2) ≠ 0)).2
  ring

theorem learned {x : ℕ → ℝ} {c : ℝ} (h : Law x c) : Law x (fit x) := by
  by_cases a : x = fun _ => 0
  · rw [a]; intro n; simp
  · rwa [calibrated h a]

theorem four {x y : ℕ → ℝ} {c d : ℝ} (h : Law x c) (k : Law y d)
    (a : x 0 = y 0) (b : x 1 = y 1) (e : x 2 = y 2) (f : x 3 = y 3) :
    x = y := by
  have eq : fit x = fit y := by unfold fit; rw [a,b,e,f]
  exact unique x y (fit y) (eq ▸ learned h) (learned k) a b

def tick : (ℝ × ℝ × ℝ) ≃ (ℝ × ℝ × ℝ) where
  toFun p := (p.1,p.2.2,2*p.1*p.2.2-p.2.1)
  invFun p := (p.1,2*p.1*p.2.1-p.2.2,p.2.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

theorem replay {x : ℕ → ℝ} {c : ℝ} (h : Law x c) (n : ℕ) :
    tick^[n] (fit x,x 0,x 1) = (fit x,x n,x (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change (_,_,2 * fit x * x (n+1) - x n) = _
    rw [← learned h n,add_sub_cancel_right]

theorem forecast_bound {x y : ℕ → ℝ} {c d ε : ℝ} (hx : Law x c) (hy : Law y d)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (a : |x 0 - y 0| ≤ ε) (b : |x 1 - y 1| ≤ ε)
    (e : |x 2 - y 2| ≤ ε) (f : |x 3 - y 3| ≤ ε) :
    |x 4 - y 4| ≤ 15 * ε := by
  have h := abs_nonneg (x 0 - y 0) |>.trans a
  have p : |2*(c+d)| ≤ 4 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le c d]
  have q : |2+4*c*d| ≤ 6 := by
    have t := abs_add_le (2:ℝ) (4*c*d)
    rw [abs_mul,abs_mul] at t
    norm_num at t
    nlinarith [mul_le_mul hc hd (abs_nonneg d) (by norm_num)]
  have rel : x 4 - y 4 = 2*(c+d)*((x 3-y 3)+(x 1-y 1)) -
      (2+4*c*d)*(x 2-y 2) - (x 0-y 0) := by
    linear_combination hx 2 - hy 2 - 2*d * hx 1 + 2*c * hy 1 + hx 0 - hy 0
  rw [rel]
  have z : |(x 3-y 3)+(x 1-y 1)| ≤ 2*ε := by linarith [abs_add_le (x 3-y 3) (x 1-y 1)]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_sub _ _) a).trans ?_
  rw [abs_mul,abs_mul (2+4*c*d)]
  linarith [mul_le_mul p z (abs_nonneg _) (by norm_num),
    mul_le_mul q e (abs_nonneg _) (by norm_num)]

def dip (a : ℝ) := wave a 1 (-cos a / sin a)

theorem dip_data (a : ℝ) (s : sin a ≠ 0) :
    dip a 0 = 1 ∧ dip a 1 = 0 ∧ dip a 2 = -1 ∧ dip a 3 = -2*cos a := by
  have h : Law (dip a) (cos a) := recurrence _ _ _
  have t : dip a 0 = 1 := by simp [dip,wave]
  have u : dip a 1 = 0 := by simp [dip,wave,div_mul_cancel₀ _ s]
  have v := h 0
  have w := h 1
  norm_num [t,u] at v w
  have r : dip a 2 = -1 := by linarith
  exact ⟨t,u,r,by rw [w,r]; ring⟩

theorem three_fail : ∃ a b : ℝ, dip a 0 = dip b 0 ∧ dip a 1 = dip b 1 ∧
    dip a 2 = dip b 2 ∧ dip a 3 ≠ dip b 3 := by
  refine ⟨π/2,π/3,?_⟩
  obtain ⟨a,b,c,d⟩ := dip_data (π/2) (by simp)
  obtain ⟨e,f,g,h⟩ := dip_data (π/3) (by rw [sin_pi_div_three]; positivity)
  simp [a,b,c,d,e,f,g,h,cos_pi_div_three]

end
end DeepThought.UnknownStep
