import PeriodicStretch

namespace DeepThought.GrowthWindow
open Real PeriodicStretch
open ShearStretch (dt)
noncomputable section

def rate (ν t x y z : ℝ) :=
  dt (density ν) t x y z + adv ν (density ν) t x y z

theorem paired (ν t x y z : ℝ) :
    rate ν t x y z + rate ν t (x+π) (y+π) (z+π) = -4*ν*density ν t x y z := by
  unfold rate
  rw [material,material,opposite]
  simp [density,u,v,w,a]
  ring

theorem window (ν t : ℝ) (hn : 0 ≤ ν) :
    (∃ x y z, 0 < rate ν t x y z) ↔ ν < √2*d ν t := by
  have hd : 0 < d ν t := exp_pos _
  constructor
  · rintro ⟨x,y,z,h⟩
    unfold rate at h
    rw [material] at h
    by_contra! le
    have g : 0 ≤ density ν t x y z := by unfold density; positivity
    linarith [ceiling ν t x y z, mul_le_mul_of_nonneg_right le g]
  · intro h
    let q := ν / d ν t
    have lt : q < √2 := (div_lt_iff₀ hd).mpr h
    have hq : 0 ≤ q := div_nonneg hn hd.le
    let c := (q+√2)/(2*√2)
    have hc : 0 < c := by unfold c; positivity
    have cu : c < 1 := (div_lt_iff₀ (by positivity : 0 < 2*√2)).mpr (by linarith)
    let x := arccos c - π/4
    have r : cos x - sin x = √2*c := by
      unfold x
      rw [cos_sub,sin_sub,cos_pi_div_four,sin_pi_div_four,cos_arccos (by linarith) cu.le]
      ring
    have e : √2*c = (q+√2)/2 := by unfold c; field_simp
    have pos : 0 < (a x x)^2 := by
      unfold a
      have sqr : (cos x-sin x)^2 < (√2)^2 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
      rw [Real.sq_sqrt (by norm_num)] at sqr
      nlinarith [sin_sq_add_cos_sq x]
    have gt : ν < (cos x-sin x)*d ν t := (div_lt_iff₀ hd).mp (by change q < _; linarith)
    refine ⟨x,x,x,?_⟩
    unfold rate
    rw [material,production]
    have p := mul_pos (mul_pos (sq_pos_of_pos hd) pos) (sub_pos.mpr gt)
    unfold density u v w trilinear
    linarith

theorem end_time (ν t : ℝ) (hn : 0 < ν) :
    (∃ x y z, 0 < rate ν t x y z) ↔ t < log (√2/ν)/ν := by
  rw [window ν t hn.le,lt_div_iff₀ hn,Real.lt_log_iff_exp_lt (by positivity),
      lt_div_iff₀ hn]
  unfold d
  rw [neg_mul,exp_neg,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _),mul_comm t ν,mul_comm ν]

end
end DeepThought.GrowthWindow
