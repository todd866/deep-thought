import ObserverHopf
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

noncomputable section
namespace DeepThought.ObserverHolonomy
open ObserverHopf Finset

def vertical (p v : Pair) := p.a*v.b-p.b*v.a+p.c*v.d-p.d*v.c

theorem twist (p v : Pair) (unit : power p = 1) (hor : vertical p v = 0) (a : ℝ) :
    power ⟨v.a-a*p.b,v.b+a*p.a,v.c-a*p.d,v.d+a*p.c⟩ = power v + a^2 := by
  unfold power at unit ⊢
  unfold vertical at hor
  linear_combination a^2*unit + 2*a*hor

-- Point and velocity after factoring out the common rotation exp(-ias).
def point (a b c s : ℝ) : Pair := ⟨c,a*s,b*s,0⟩
def velocity (a b c s : ℝ) : Pair := ⟨-s+a^2*s,0,b*c,-a*b*s⟩

theorem witness (a b c s : ℝ) (ab : a^2+b^2 = 1) (cs : c^2+s^2 = 1) :
    power (point a b c s) = 1 ∧
    vertical (point a b c s) (velocity a b c s) = 0 ∧
    power (velocity a b c s) = b^2 := by
  simp only [power,vertical,point,velocity]
  refine ⟨?_,?_,?_⟩
  · linear_combination s^2*ab + cs
  · linear_combination -a*s^2*ab
  · linear_combination (a^2-1)*s^2*ab + b^2*cs

-- Units of π. The phase φ lies in [0,1], the gap budget is x.
theorem gap (φ x y : ℝ) (hφ : φ ≤ 1) (hy : 0 ≤ y) (circle : x^2+y^2 = 1) :
    φ*(2-φ) ≤ x^2 ↔ φ ≤ 1-y := by
  constructor
  · intro h
    by_contra! bad
    nlinarith
  · intro h
    nlinarith

theorem uniform {n : ℕ} (x y : Fin n → ℝ) (m s : ℝ)
    (cs : m^2+s^2 = 1) (hs : 0 < s)
    (circle : ∀ i, x i ^ 2 + y i ^ 2 = 1)
    (total : ∑ i, x i = n*m) :
    (n:ℝ)*(1-s) ≤ ∑ i, (1-y i) := by
  have bound (i : Fin n) : m*x i + s*y i ≤ 1 := by
    nlinarith [circle i, sq_nonneg (m-x i), sq_nonneg (s-y i)]
  have h := sum_le_sum (s := univ) (fun i _ => bound i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum,total] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  rw [sum_sub_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  apply le_of_mul_le_mul_left _ hs
  nlinarith [congrArg (fun z : ℝ => (n:ℝ)*z) cs]

theorem fullCircle (n s : ℝ) (hn : 1 ≤ n) (hs : 0 ≤ s) :
    1 ≤ n*(1-s) ↔ 2*n-1 ≤ n^2*(1-s^2) := by
  have a : 0 ≤ n*s := mul_nonneg (by linarith) hs
  constructor
  · intro h
    nlinarith [sq_le_sq₀ a (show 0 ≤ n-1 by linarith) |>.mpr (show n*s ≤ n-1 by linarith)]
  · intro h
    by_contra! b
    nlinarith [mul_pos (show 0 < n*s-(n-1) by linarith) (show 0 < n*s+(n-1) by linarith)]

end DeepThought.ObserverHolonomy
