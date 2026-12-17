import CollectiveReadout
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DeepThought.TwinGap
open Real
noncomputable section
variable {n : ℕ}

def chord (a b : ℝ) := 2*sin ((a-b)/2)
def drive (w q : Fin n → ℝ) (a : ℝ) := ∑ j, w j * sin (q j-a)
def gap (r a b v : ℝ) := (r*chord a b)^2 + v^2

theorem lipschitz (w q : Fin n → ℝ) (a b : ℝ) :
    |drive w q a - drive w q b| ≤ (∑ j, |w j|)*|chord a b| := by
  unfold drive
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_sub_comm,Real.sin_sub_sin,show q i-b-(q i-a) = a-b by ring,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem floor_rate (r h v c F : ℝ) (hr : 0 < r)
    (hc : |c| ≤ 1) (hf : |F| ≤ r^2 * |h|) :
    0 ≤ 2*r*((r*h)^2+v^2) + (2*(r*h)*(r*(c*v)) + 2*v*F) := by
  have x : |2*(r*h)*(r*(c*v))| ≤ 2*r^2*|h| *|v| := by
    simp only [abs_mul,abs_of_pos hr,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      _ ≤ 2*(r*|h|)*(r*(1*|v|)) := by gcongr
      _ = _ := by ring
  have y : |2*v*F| ≤ 2*|v| *(r^2*|h|) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hf (by positivity)
  have z := mul_nonneg hr.le (sq_nonneg (r*|h|-|v|))
  have p : 0 ≤ r*((r*|h|-|v|)^2) := z
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at p
  linarith [(abs_le.mp x).1,(abs_le.mp y).1]

def weightedGap (r : ℝ) (a b v : ℝ → ℝ) (t : ℝ) :=
  exp (2*r*t)*gap r (a t) (b t) (v t)

theorem lower (r : ℝ) (hr : 0 < r) (w : Fin n → ℝ) (hw : ∑ j, |w j| ≤ r^2)
    (q : ℝ → Fin n → ℝ) (a b v : ℝ → ℝ)
    (hx : ∀ t, HasDerivAt (fun u => a u-b u) (v t) t)
    (hv : ∀ t, HasDerivAt v (drive w (q t) (a t)-drive w (q t) (b t)) t) :
    Monotone (weightedGap r a b v) := by
  have step (t : ℝ) : ∃ d, HasDerivAt (weightedGap r a b v) d t ∧ 0 ≤ d := by
    let c := cos ((a t-b t)/2)
    let F := drive w (q t) (a t)-drive w (q t) (b t)
    have dh : HasDerivAt (fun u => chord (a u) (b u)) (c*v t) t := by
      convert (((hx t).div_const 2).sin.const_mul 2) using 1
      · rfl
      unfold c
      ring
    have de : HasDerivAt (fun u => exp (2*r*u)) (exp (2*r*t)*(2*r)) t := by
      simpa using! ((hasDerivAt_id' t).const_mul (2*r)).exp
    have d := de.mul (((dh.const_mul r).pow 2).add ((hv t).pow 2))
    refine ⟨_,d,?_⟩
    have hf : |F| ≤ r^2 * |chord (a t) (b t)| :=
      (lipschitz w (q t) (a t) (b t)).trans (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
    have z := mul_nonneg (exp_pos (2*r*t)).le
      (floor_rate r (chord (a t) (b t)) (v t) c F hr (abs_cos_le_one _) hf)
    change 0 ≤ exp (2*r*t)*(2*r)*((r*chord (a t) (b t))^2+(v t)^2) +
      exp (2*r*t)*(↑(2:ℕ)*(r*chord (a t) (b t))^(2-1)*(r*(c*v t)) +
      ↑(2:ℕ)*(v t)^(2-1)*F)
    norm_num
    linarith
  apply monotone_of_deriv_nonneg
  · intro t
    obtain ⟨_,d,_⟩ := step t
    exact d.differentiableAt
  · intro t
    obtain ⟨_,d,p⟩ := step t
    rwa [d.deriv]

theorem no_merge {r : ℝ} {a b v : ℝ → ℝ} (m : Monotone (weightedGap r a b v))
    {t : ℝ} (ht : 0 ≤ t) (p : 0 < gap r (a 0) (b 0) (v 0)) :
    0 < gap r (a t) (b t) (v t) := by
  have h := m ht
  simp only [weightedGap,mul_zero,exp_zero,one_mul] at h
  exact pos_of_mul_pos_right (p.trans_le h) (exp_pos _).le

theorem delay {r : ℝ} {a b v : ℝ → ℝ} (m : Monotone (weightedGap r a b v))
    {t E : ℝ} (ht : 0 ≤ t) (hE : 0 < E)
    (p : 0 < gap r (a 0) (b 0) (v 0)) (small : gap r (a t) (b t) (v t) ≤ E) :
    log (gap r (a 0) (b 0) (v 0) / E) ≤ 2*r*t := by
  have h := m ht
  simp only [weightedGap,mul_zero,exp_zero,one_mul] at h
  rw [Real.log_le_iff_le_exp (div_pos p hE),div_le_iff₀ hE]
  exact h.trans (mul_le_mul_of_nonneg_left small (exp_pos _).le)

end
end DeepThought.TwinGap
