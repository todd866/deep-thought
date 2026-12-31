import Mathlib

namespace DeepThought.WireSelection

-- Each probe is a pair of addresses. The data and wiring move together.
variable {A : Type} {m : ℕ}
abbrev Sample (A : Type) (m : ℕ) := Fin m → A × A
abbrev Device (A : Type) (m : ℕ) := Equiv.Perm A × Sample A m

def act (t : Equiv.Perm A) (x : Sample A m) : Sample A m :=
  fun i => (t (x i).1, t (x i).2)

def agree (a b : Bool) : ℕ := if a = b then 1 else 0

def score (out : A → Bool) (p : Equiv.Perm A) (x : Sample A m) : ℕ :=
  ∑ i, agree (out (p (x i).1)) (out (p (x i).2))

def trade (t : Equiv.Perm A) (z : Device A m) : Device A m :=
  (t.trans z.1, act t z.2)

abbrev prefer (out : A → Bool) (t : Equiv.Perm A) (z : Device A m) : Prop :=
  score out z.1 z.2 ≤ score out (t.trans z.1) z.2

def step (out : A → Bool) (t : Equiv.Perm A) (z : Device A m) : Device A m :=
  if score out z.1 z.2 ≤ score out (t.trans z.1) z.2 then trade t z else z

theorem tradeTwice (t : Equiv.Perm A) (ht : Function.Involutive t) (z : Device A m) :
    trade t (trade t z) = z := by
  apply Prod.ext
  · ext a; simp [trade,ht a]
  · funext i; simp [trade,act,ht _]

theorem scoresStay (out : A → Bool) (t : Equiv.Perm A) (ht : Function.Involutive t)
    (z : Device A m) : prefer out t (trade t z) ↔ prefer out t z := by
  simp only [prefer,score,trade,act,Equiv.trans_apply,ht _]

theorem reversible (out : A → Bool) (t : Equiv.Perm A) (ht : Function.Involutive t) :
    Function.Involutive (step (m:=m) out t) := by
  intro z
  by_cases h : prefer out t z
  · unfold step
    rw [ite_eq_left h, ite_eq_left ((scoresStay out t ht z).mpr h), tradeTwice t ht]
  · unfold step
    rw [ite_eq_right h,ite_eq_right h]

theorem exchange (out : A → Bool) [DecidableEq A] (a b : A) :
    Function.Involutive (step (m:=m) out (Equiv.swap a b)) :=
  reversible out _ (fun i => Equiv.swap_apply_self a b i)

-- The informative probability and the conditional sign bias factor the gap.
-- x is the absolute signed overlap, j its numerator with denominator r.
def meanScore (x : ℚ) := 1/2 + x^2/4
def informative (r : ℚ) := (4*r-2)/(4*r^2)

theorem scoreGap (r j : ℚ) (h : 2 ≤ r) :
    meanScore ((j+1)/r) - meanScore (j/r) =
    informative r * ((2*j+1)/(4*r-2)) := by
  unfold meanScore informative
  have hr : 0 < r := by linarith
  have h' : 0 < 4*r-2 := by linarith
  have hd : r*4-2 ≠ 0 := by linarith
  field_simp [hd]
  ring

theorem innerBias (r j : ℚ) (hr : 2 ≤ r) (hj : 1 ≤ j) :
    j/r/4 ≤ (2*j-1)/(4*r-2) := by
  have a : 0 < r := by linarith
  have b : 0 < 4*r-2 := by linarith
  rw [le_div_iff₀ b]
  field_simp
  nlinarith

-- The chord of a concave sign response h between 0 and 1/32.
theorem chord (x lo mid : ℚ) (hx : 0 ≤ x) (h : 1/2 ≤ mid) (c : 8*x*mid ≤ lo) :
    4*x ≤ lo := by nlinarith

theorem compareOdds (x a b : ℚ) (hx : 0 ≤ x) (ha : a ≤ 1) (hb : b ≤ 1)
    (gap : 4*x ≤ a-b) : (1+x)^2*b ≤ (1-x)^2*a := by
  have h : 0 ≤ a-b := by linarith
  nlinarith [mul_nonneg (sq_nonneg x) h, mul_nonneg hx (by linarith : 0 ≤ 2-a-b)]

theorem innerRate (r j : ℚ) (h : 2 ≤ r) (hj : 8*j ≤ r) :
    (4*r*(4*r-1)/2)/32 ≤ (r-j)^2/2 := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ r-8*j) (by linarith : 0 ≤ 15*r-8*j)]

theorem outerRate (r j : ℚ) (hr : 2 ≤ r) (hj : j ≤ r-1) :
    4*((r+j)^2/(2*(4*r)^2)) ≤ (r-j)^2/2 := by
  have a : 0 < r := by linarith
  field_simp
  have d : |r+j| ≤ 2*r*(r-j) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (by linarith : 0 ≤ r-j-1)
      (by linarith : 0 ≤ 2*r-1)]
  nlinarith [sq_le_sq.mpr (d.trans (le_abs_self _))]

theorem driftNear (a b prev next : ℚ) (hp : 0 ≤ prev) (hh : prev+32 ≤ next)
    (rate : 1/32 ≤ a) (outward : b ≤ a) : 1 ≤ a*next-b*prev := by
  nlinarith [mul_nonneg (sub_nonneg.mpr outward) hp,
    mul_nonneg (by linarith : 0 ≤ a) (sub_nonneg.mpr hh)]

theorem driftFar (a b prev next : ℚ) (hb : 0 ≤ b) (hs : prev ≤ next) (hn : 0 ≤ next)
    (rate : 2 ≤ a*next) (outward : 4*b ≤ a) : 1 ≤ a*next-b*prev := by
  nlinarith [mul_nonneg (sub_nonneg.mpr outward) hn, mul_nonneg hb (sub_nonneg.mpr hs)]

theorem squareSum (k : ℕ) :
    (∑ j ∈ Finset.range k, 1/((j:ℚ)+1)^2) ≤ 2 - 1/(k:ℚ) := by
  induction k with
  | zero => norm_num
  | succ j ih =>
    rw [Finset.sum_range_succ]
    push_cast
    by_cases hz : j = 0
    · subst j; norm_num
    have a : (0:ℚ) < j := by exact_mod_cast Nat.pos_of_ne_zero hz
    have b : 1/((j:ℚ)+1)^2 ≤ 1/(j:ℚ)-1/((j:ℚ)+1) := by
      field_simp
      linarith
    linarith

theorem spanBound (r : ℚ) (hr : 2 ≤ r) :
    16*r*(r+1) + 8*(4*r*(4*r-1)/2) < 6*(4*r)^2 := by nlinarith

-- With β=1/2 on an informative pair, its moment at z=1/2 is 7/8.
theorem exitMoment (s : ℚ) : 1-s+s*(3/4*(1/2)+1/4*2) = 1-s/8 := by ring

theorem eightVotes :
    (20+7*(6/7)+5*(7/6):ℚ)/32 = 191/192 ∧
    (20+9*(6/7)+3*(7/6):ℚ)/32 < 191/192 ∧
    8*(7/8:ℚ)^2/28^2 = 1/128 ∧ (191/192:ℚ)^739 < 1/8 := by decide +kernel

theorem eightRisk :
    let H : ℚ := 10^9
    let lo : ℚ := 1012/10^21
    let hi : ℚ := 9613/10^22
    H*lo-H*(H-1)/2*lo^2 > 1/H ∧
    (127/128)^5120 + (H+10240)*hi + 8*H*(27/28)^2048 +
    H*(4/3)^4*(31/32)^5912 < 962/10^12 := by decide +kernel

-- Count probes whose two hidden parities agree. On the reduced state space
-- the reference density is c * 3^N, including uniform proposals and initial map.
section Account
variable {Ω : Type} [Fintype Ω]

def mass (w : Ω → ℝ) (A : Ω → Bool) : ℝ :=
  ∑ x, if A x then w x else 0

theorem exactTilt (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (E : Equiv.Perm Ω)
    (A : Ω → Bool) :
    (∑ x, if A (E x) then w x * (w (E x) / w x) else 0) = mass w A := by
  rw [mass, ← Equiv.sum_comp E (fun x => if A x then w x else 0)]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_div_cancel₀ _ (hw x).ne']

omit [Fintype Ω] in
theorem oddsFromCount (c : ℝ) (hc : 0 < c) (N : Ω → ℕ) (E : Equiv.Perm Ω)
    (x : Ω) :
    (c*3^(N (E x))) / (c*3^(N x)) = (3:ℝ)^(N (E x))/(3:ℝ)^(N x) := by
  exact mul_div_mul_left _ _ hc.ne'

theorem pathBudget (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (E : Equiv.Perm Ω)
    (A : Ω → Bool) (K : ℝ) (hK : 0 ≤ K) :
    (∑ x, if A (E x) ∧ w x ≤ K*w (E x) then w x else 0) ≤ K * mass w A := by
  rw [mass, ← Equiv.sum_comp E (fun x => if A x then w x else 0),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with h g g
  · exact h.2
  · exact False.elim (g h.1)
  · exact mul_nonneg hK (hw _).le
  · simp

omit [Fintype Ω] in
theorem logCount (c : ℝ) (hc : 0 < c) (N : Ω → ℕ) (E : Equiv.Perm Ω) (x : Ω) :
    Real.log (c*3^(N x)) - Real.log (c*3^(N (E x))) =
    ((N x : ℝ) - N (E x)) * Real.log 3 := by
  rw [Real.log_mul hc.ne' (by positivity), Real.log_mul hc.ne' (by positivity),
    Real.log_pow, Real.log_pow]
  ring

-- A tilted reference law gives the lower bound on mean log-odds.
theorem logBudget (w : Ω → ℝ) (hw : ∀ x, 0 < w x) (E : Equiv.Perm Ω)
    (f : Ω → ℝ) (hf : ∀ x, 0 < f x)
    (norm : ∑ x, w x * f x = ∑ x, w x) :
    (∑ x, w x * Real.log (f (E x))) ≤
    ∑ x, w x * (Real.log (w x) - Real.log (w (E x))) := by
  have single (x : Ω) :
      w x * Real.log (f (E x)) ≤
      w x * (Real.log (w x) - Real.log (w (E x))) + (w (E x)*f (E x) - w x) := by
    have ha := hw x
    have hb := hw (E x)
    have hd := hf (E x)
    have u := Real.log_le_sub_one_of_pos (show 0 < w (E x)*f (E x)/w x by positivity)
    rw [Real.log_div (by positivity) ha.ne', Real.log_mul hb.ne' hd.ne'] at u
    have v := mul_le_mul_of_nonneg_left u ha.le
    rw [mul_sub (w x) (_ / _) _, mul_div_cancel₀ _ ha.ne'] at v
    linarith
  have a := Finset.sum_le_sum (s := Finset.univ) (fun x _ => single x)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp E (fun x => w x * f x), norm, sub_self,add_zero] at a
  exact a

end Account

end DeepThought.WireSelection
