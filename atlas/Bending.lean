import HiddenJet
noncomputable section
namespace DeepThought.Bending
open HiddenJet
open MeasureTheory

def cost (L : ℝ) (b : ℝ → ℝ) := ∫ x in (0:ℝ)..L, b x ^ 2

structure Path (L A : ℝ) where
  p : ℝ → ℝ
  v : ℝ → ℝ
  b : ℝ → ℝ
  dp : ∀ x, HasDerivAt p (v x) x
  dv : ∀ x, HasDerivAt v (b x) x
  smooth : Continuous b
  left : p 0 = 0
  flat : v 0 = 0
  right : p L = 0
  slope : v L = A

variable {L A : ℝ}

def w (L A x : ℝ) := (6*A/L^2)*x + (-2*A/L)

def flux (f : Path L A) (x : ℝ) :=
  let a := 6*A/L^2
  let b := -2*A/L
  2*(a*x+b)*f.v x - 2*a*f.p x - (a^2*x^3/3+a*b*x^2+b^2*x)

theorem derivativeFlux (f : Path L A) (x : ℝ) :
    HasDerivAt (flux f) (f.b x ^ 2 - (f.b x - w L A x)^2) x := by
  let a := 6*A/L^2
  let b := -2*A/L
  have dx := hasDerivAt_id' x
  have u := ((((dx.const_mul a).add_const b).const_mul 2).mul (f.dv x)).sub
    ((f.dp x).const_mul (2*a))
  have t := ((((dx.pow 3).const_mul (a^2)).div_const 3).add
    ((dx.pow 2).const_mul (a*b))).add (dx.const_mul (b^2))
  convert u.sub t using 1
  · rfl
  simp only [w,a,b]
  ring

theorem gap (h : 0 < L) (f : Path L A) :
    cost L f.b = 4*A^2/L + cost L (fun x => f.b x - w L A x) := by
  have c := f.smooth
  have i : Continuous (fun x => f.b x ^ 2) := c.pow 2
  have j : Continuous (fun x => (f.b x - w L A x)^2) := by unfold w; fun_prop
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := L) (fun x _ => derivativeFlux f x)
    ((i.sub j).intervalIntegrable _ _)
  change (∫ x in (0:ℝ)..L, f.b x ^ 2 - (f.b x - w L A x)^2) = _ at e
  rw [intervalIntegral.integral_sub (i.intervalIntegrable _ _) (j.intervalIntegrable _ _)] at e
  have b : flux f L - flux f 0 = 4*A^2/L := by
    simp only [flux,f.left,f.right,f.flat,f.slope]
    field_simp
    ring
  rw [b] at e
  exact sub_eq_iff_eq_add.mp e

theorem lower (h : 0 < L) (f : Path L A) : 4*A^2/L ≤ cost L f.b := by
  rw [gap h f]
  apply le_add_of_nonneg_right
  exact intervalIntegral.integral_nonneg h.le (fun _ _ => sq_nonneg _)

def cubic (L A : ℝ) (h : 0 < L) : Path L A where
  p x := A*(x^3-L*x^2)/L^2
  v x := A*(3*x^2-2*L*x)/L^2
  b := w L A
  dp x := by
    have d := hasDerivAt_id' x
    convert (((d.pow 3).sub ((d.pow 2).const_mul L)).const_mul A).div_const (L^2) using 1
    ring
  dv x := by
    have d := hasDerivAt_id' x
    convert ((((d.pow 2).const_mul 3).sub (d.const_mul (2*L))).const_mul A).div_const (L^2) using 1
    unfold w
    field_simp
    ring
  smooth := by unfold w; fun_prop
  left := by simp
  flat := by simp
  right := by ring
  slope := by field_simp; ring

theorem attained (h : 0 < L) (A : ℝ) : cost L (cubic L A h).b = 4*A^2/L := by
  rw [gap h]
  simp [cubic,cost]

def K (L A : ℝ) := (1/(1+L^2)-A^2)/(1+L^2)

theorem link (p : Poly) (root : p.eval L = 0) :
    atRoot p L root = K L ((Polynomial.derivative p).eval L) := by
  rw [atRoot,(normalProjection L).2,K]

theorem threshold (L A : ℝ) : K L A < 0 ↔ 1/(1+L^2) < A^2 := by
  rw [K,div_lt_iff₀ (by positivity),zero_mul,sub_neg]

theorem safe (h : 0 < L) (f : Path L A)
    (budget : cost L f.b ≤ 4*(1/(1+L^2))/L) : 0 ≤ K L A := by
  rw [← not_lt,threshold]
  have t := (div_le_div_iff_of_pos_right h).mp ((lower h f).trans budget)
  linarith

end DeepThought.Bending
