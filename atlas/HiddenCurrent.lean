import Mathlib
namespace DeepThought.HiddenCurrent
open Real
noncomputable section

/-- Sign product distribution at b=1 in FlowExchange. At each tick
keep the current sign with probability 1/2, otherwise redraw. -/
def pi0 (x : Bool) : ℝ := if x then 5/8 else 3/8
def visible (x y : Bool) := ((if x = y then 1 else 0) + pi0 y) / 2
def share (t : ℝ) := exp t / (1 + exp t)

/-- Two physically distinct, time-reversal paired routes per edge. -/
def route (t : ℝ) (x y k : Bool) :=
  visible x y * (if x = y then 1/2 else if k = x then share t else 1 - share t)

theorem valid (t : ℝ) (x y k : Bool) : 0 < route t x y k := by
  have a : 0 < share t := by unfold share; positivity
  have b : share t < 1 := by
    unfold share; exact (div_lt_one (by positivity)).mpr (by linarith)
  have h : 0 < visible x y := by cases x <;> cases y <;> norm_num [visible,pi0]
  unfold route
  apply mul_pos h
  split_ifs <;> linarith

theorem marginal (t : ℝ) (x y : Bool) :
    route t x y false + route t x y true = visible x y := by
  cases x <;> cases y <;> simp [route] <;> ring

theorem stochastic (x : Bool) : visible x false + visible x true = 1 := by
  cases x <;> norm_num [visible,pi0]

theorem stationary (y : Bool) :
    pi0 false * visible false y + pi0 true * visible true y = pi0 y := by
  cases y <;> norm_num [pi0,visible]

theorem balanced (x y : Bool) : pi0 x * visible x y = pi0 y * visible y x := by
  cases x <;> cases y <;> norm_num [pi0,visible]

/-- Sum over both hidden routes at each step. -/
def path (t : ℝ) (x : Bool) : List Bool → ℝ
  | [] => 1
  | y :: ys => route t x y false * path t y ys + route t x y true * path t y ys

theorem invisible (t u : ℝ) (x : Bool) (ys : List Bool) :
    path t x ys = path u x ys := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih => rw [path,path,← add_mul,← add_mul,marginal,marginal,ih]

def fwd (t : ℝ) (k : Bool) := pi0 true * route t true false k
def rev (t : ℝ) (k : Bool) := pi0 false * route t false true k
def cost (t : ℝ) (k : Bool) := (fwd t k - rev t k) * log (fwd t k / rev t k)
def production (t : ℝ) := cost t true + cost t false

theorem edge (t : ℝ) :
    fwd t true = 15/128 * (exp t / (1+exp t)) ∧
    rev t true = 15/128 * (1 / (1+exp t)) ∧
    fwd t false = rev t true ∧ rev t false = fwd t true := by
  have h : 0 < 1 + exp t := by positivity
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [fwd,rev,route,visible,pi0,share] <;> field_simp <;> ring

theorem entropy (t : ℝ) :
    production t = 15/64 * ((exp t - 1) / (exp t + 1)) * t := by
  obtain ⟨a,b,c,d⟩ := edge t
  have p : 0 < exp t := exp_pos _
  have q : 0 < 1 + exp t := by positivity
  have ratio : fwd t true / rev t true = exp t := by rw [a,b]; field_simp
  unfold production cost
  rw [c,d,← inv_div (fwd t true) (rev t true),ratio,log_inv,log_exp,a,b]
  field_simp
  ring

theorem equilibrium : production 0 = 0 := by rw [entropy]; ring

theorem noCeiling (M : ℝ) :
    ∃ t : ℝ, M < production t ∧ ∀ x ys, path t x ys = path 0 x ys := by
  let t := 2 + 10 * |M|
  have ht : 2 ≤ t := by unfold t; linarith [abs_nonneg M]
  have e : 3 ≤ exp t := by linarith [add_one_le_exp t]
  have r : 1/2 ≤ (exp t - 1)/(exp t + 1) := by
    apply (le_div_iff₀ (by positivity : 0 < exp t + 1)).mpr
    linarith
  refine ⟨t,?_,invisible t 0⟩
  rw [entropy]
  have z := mul_le_mul_of_nonneg_right r (by linarith : 0 ≤ t)
  have a : t = 2 + 10 * |M| := rfl
  linarith [le_abs_self M,abs_nonneg M]

def noisy (e q : ℝ) : ℕ → ℝ
  | 0 => q
  | n+1 => (1-e)*noisy e q n + e*(1-noisy e q n)

theorem attenuation (e q : ℝ) (n : ℕ) :
    2*noisy e q n - 1 = (2*q-1)*(1-2*e)^n := by
  induction n with
  | zero => simp [noisy]
  | succ n ih =>
    rw [noisy,pow_succ,← mul_assoc,← ih]; ring

def deficit (q : ℝ) := q*log (2*q) + (1-q)*log (2*(1-q))

/-- The two parity sectors each contain m equally likely microstates. -/
def fullDeficit (m q : ℝ) :=
  m*((q/m)*log ((q/m)*(2*m))) + m*(((1-q)/m)*log (((1-q)/m)*(2*m)))

theorem compress {m : ℝ} (hm : 0 < m) (q : ℝ) : fullDeficit m q = deficit q := by
  unfold fullDeficit deficit
  rw [show q/m*(2*m) = 2*q by field_simp,
      show (1-q)/m*(2*m) = 2*(1-q) by field_simp]
  field_simp

theorem grows : StrictMonoOn deficit (Set.Ioo (1/2 : ℝ) 1) := by
  have derivD (x : ℝ) (hx : x ∈ Set.Ioo (1/2 : ℝ) 1) :
      HasDerivAt deficit (log (2*x) - log (2*(1-x))) x := by
    have a : 0 < 2*x := by linarith [hx.1]
    have b : 0 < 2*(1-x) := by linarith [hx.2]
    have d := hasDerivAt_id' x
    have u := d.const_sub 1
    have h := (d.mul ((d.const_mul 2).log a.ne')).add (u.mul ((u.const_mul 2).log b.ne'))
    have hx0 : 0 < x := by linarith
    have hx1 : 0 < 1-x := by linarith
    change HasDerivAt deficit _ x at h
    convert h using 1
    field_simp; ring
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (derivD x hx).continuousAt.continuousWithinAt)
  intro x hx
  have m := interior_subset hx
  rw [(derivD x m).deriv]
  have lt : 2*(1-x) < 2*x := by linarith [m.1]
  exact sub_pos.mpr (Real.strictMonoOn_log (by show 0 < 2*(1-x); linarith [m.2])
    (by show 0 < 2*x; linarith [m.1]) lt)

theorem moreFlips {e q : ℝ} (ep : 0 < e) (eb : e < 1/2)
    (qp : 1/2 < q) (qb : q < 1) (n : ℕ) :
    deficit q - deficit (noisy e q n) < deficit q - deficit (noisy e q (n+1)) := by
  have bounds (k : ℕ) : noisy e q k ∈ Set.Ioo (1/2 : ℝ) 1 := by
    have p : 0 < 1-2*e := by linarith
    have a : 0 < 2*q-1 := by linarith
    have l := mul_pos a (pow_pos p k)
    have h := mul_le_of_le_one_right a.le (pow_le_one₀ p.le (by linarith : 1-2*e ≤ 1) (n:=k))
    constructor <;> linarith [attenuation e q k]
  apply sub_lt_sub_left
  apply grows (bounds _) (bounds _)
  rw [noisy]
  nlinarith [mul_pos ep (sub_pos.mpr (bounds n).1)]
end
end DeepThought.HiddenCurrent
