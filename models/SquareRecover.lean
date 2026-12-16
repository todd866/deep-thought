import SquareLocal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Embed a two-question parity game into four cells. Outside them
both players agree unconditionally. Scores below assume the indicated
two-qubit correlations, with the two blocks weighted equally. -/
namespace DeepThought.SquareRecover
open SquareLocal
noncomputable section

def row (i : Index) (a : Bit) : Index → Bit :=
  if i = 2 then fun j => if j = 1 then 0 else 1
  else fun j => if j = 2 then 0 else a

def col (j : Index) (b : Bit) : Index → Bit :=
  if j = 2 then fun i => if i = 2 then 1 else 0
  else if j = 0 then fun i => if i = 2 then 1 else b
  else fun i => if i = 0 then b else if i = 1 then b+1 else 0

theorem legal : ∀ (i : Index) (x : Bit),
    (∑ j, row i x j) = 0 ∧ (∑ j, col i x j) = 1 := by decide

theorem agreement : ∀ (i j : Index) (a b : Bit),
    row i a j = col j b i ↔ i = 2 ∨ j = 2 ∨ a+b = (if i = 1 ∧ j = 1 then 1 else 0) := by
  decide

def radius (r : ℝ) := Real.sqrt (1+r^2)

theorem positive (r : ℝ) : 0 < radius r := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg r])

theorem norm (r : ℝ) : radius r ^ 2 = 1+r^2 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg r])

theorem normalized (r : ℝ) : (1/radius r)^2 + (r/radius r)^2 = 1 := by
  rw [div_pow,div_pow,← add_div,one_pow,← norm]
  exact div_self (pow_ne_zero _ (positive r).ne')

/-- For Alice's Z,X and Bob's u Z ± v X, the signed correlations
are u,u,r v,r v. The last sign includes the losing parity flip. -/
def block (r u v : ℝ) : ℝ :=
  (5 + 2*((1+u)/2) + 2*((1+r*v)/2)) / 9

theorem optimize (r : ℝ) :
    block r (1/radius r) (r/radius r) = (7+radius r)/9 := by
  have hp := (positive r).ne'
  unfold block
  field_simp
  nlinarith [norm r]

theorem best_axes (r u v : ℝ) (unit : u^2 + v^2 = 1) :
    block r u v ≤ (7+radius r)/9 := by
  have sq : (u+r*v)^2 ≤ radius r ^ 2 := by
    rw [norm]
    nlinarith [sq_nonneg (v-r*u),congrArg (fun t : ℝ => r^2*t) unit]
  have bound : u+r*v ≤ radius r := by nlinarith [positive r]
  unfold block
  linarith

def paired (r s : ℝ) := ((7+radius r)/9 + (7+radius s)/9) / 2

theorem floor_bound (r : ℝ) : 1 ≤ radius r := by
  nlinarith [norm r,positive r,sq_nonneg r]

theorem advantage (r s : ℝ) : 8/9 < paired r s ↔ r ≠ 0 ∨ s ≠ 0 := by
  unfold paired
  constructor
  · intro h
    by_contra! e
    rw [e.1,e.2] at h
    norm_num [radius] at h
  · have strict (x : ℝ) (hx : x ≠ 0) : 1 < radius x := by
      nlinarith [norm x,positive x,sq_pos_of_ne_zero hx]
    rintro (h|h)
    · linarith [strict r h,floor_bound s]
    · linarith [strict s h,floor_bound r]

/-- For overlap x + iy, Bob uses a signed off-diagonal entry
(x + iy)/t. Contract the two conjugate off-diagonal entries with
Alice's X. The real contribution is r²/t. -/
theorem phase (x y r : ℝ) (mag : r^2 = x^2 + y^2) :
    x*(x/radius r) + y*(y/radius r) = r*(r/radius r) ∧
    (1/radius r)^2 + (x/radius r)^2 + (y/radius r)^2 = 1 := by
  constructor
  · rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div,← sq,← sq,← sq,mag]
  · rw [add_assoc,div_pow x,div_pow y,← add_div,← mag,← div_pow,normalized]

/-- The three partitions of four branches cover every possible
off-diagonal overlap. The six arguments are their magnitudes. -/
theorem no_pairing (ab cd ac bd ad bc : ℝ) :
    paired ab cd ≤ 8/9 ∧ paired ac bd ≤ 8/9 ∧ paired ad bc ≤ 8/9 ↔
    (ab = 0 ∧ cd = 0) ∧ (ac = 0 ∧ bd = 0) ∧ (ad = 0 ∧ bc = 0) := by
  simp only [← not_lt,advantage,not_or,not_not]

end
end DeepThought.SquareRecover
