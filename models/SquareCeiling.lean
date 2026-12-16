import SquareCycle
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Bounds after reducing two-output response tables to signed cycles.
Each variable below represents a unit measurement direction, with
transpose on Bob's half absorbed in his direction. -/
namespace DeepThought.SquareCeiling
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def residual (t : ℝ) (x a : E) := ‖x - t • a‖^2

theorem expand (t : ℝ) (x a : E) (ha : ‖a‖ = 1) :
    residual t x a = ‖x‖^2 - 2*t*⟪x,a⟫ + t^2 := by
  rw [residual,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,ha,
    mul_one,sq_abs]
  ring

def six (x y z a b c : E) :=
  ⟪x+y,a⟫ + ⟪y+z,b⟫ + ⟪z-x,c⟫

def gap (x y z a b c : E) :=
  ‖x-y+z‖^2 + residual (Real.sqrt 3) (x+y) a +
    residual (Real.sqrt 3) (y+z) b + residual (Real.sqrt 3) (z-x) c

theorem identity (x y z a b c : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    gap x y z a b c = 2*Real.sqrt 3*(3*Real.sqrt 3 - six x y z a b c) := by
  rw [gap,expand _ _ _ ha,expand _ _ _ hb,expand _ _ _ hc]
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_sub_left,hx,hy,hz,six,real_inner_comm z x]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem six_bound (x y z a b c : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    (12 + six x y z a b c)/18 ≤ SquareCycle.score (Real.sqrt 3 / 2) := by
  have h : 0 ≤ gap x y z a b c := by unfold gap residual; positivity
  rw [identity x y z a b c hx hy hz ha hb hc] at h
  have bound := nonneg_of_mul_nonneg_right h (by positivity)
  unfold SquareCycle.score
  linarith

theorem four_bound (x y a b : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (14 + ⟪x+y,a⟫ + ⟪x-y,b⟫)/18 ≤ (7 + Real.sqrt 2)/9 := by
  have h : 0 ≤ residual (Real.sqrt 2) (x+y) a + residual (Real.sqrt 2) (x-y) b := by
    unfold residual
    positivity
  rw [expand _ _ _ ha,expand _ _ _ hb,norm_add_sq_real,norm_sub_sq_real,hx,hy] at h
  have e : 0 ≤ 2*Real.sqrt 2*(2*Real.sqrt 2 - (⟪x+y,a⟫ + ⟪x-y,b⟫)) := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have bound := nonneg_of_mul_nonneg_right e (by positivity)
  linarith

theorem stability (x y z a b c : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    gap x y z a b c = 36*Real.sqrt 3*
      (SquareCycle.score (Real.sqrt 3/2) - (12 + six x y z a b c)/18) := by
  rw [identity x y z a b c hx hy hz ha hb hc,SquareCycle.score]
  ring

theorem rigidity (x y z a b c : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hit : (12 + six x y z a b c)/18 = SquareCycle.score (Real.sqrt 3/2)) :
    x-y+z = 0 ∧ x+y = Real.sqrt 3 • a ∧ y+z = Real.sqrt 3 • b ∧ z-x = Real.sqrt 3 • c := by
  have h := stability x y z a b c hx hy hz ha hb hc
  rw [hit,sub_self,mul_zero] at h
  unfold gap residual at h
  have vanish (u v w t : E) (e : ‖u‖^2 + ‖v‖^2 + ‖w‖^2 + ‖t‖^2 = 0) :
      u = 0 ∧ v = 0 ∧ w = 0 ∧ t = 0 := by
    have hu := sq_nonneg ‖u‖
    have hv := sq_nonneg ‖v‖
    have hw := sq_nonneg ‖w‖
    have ht := sq_nonneg ‖t‖
    refine ⟨?_,?_,?_,?_⟩ <;> apply norm_eq_zero.mp <;> nlinarith
  obtain ⟨p,q,r,s⟩ := vanish _ _ _ _ h
  exact ⟨p,sub_eq_zero.mp q,sub_eq_zero.mp r,sub_eq_zero.mp s⟩

end
end DeepThought.SquareCeiling
