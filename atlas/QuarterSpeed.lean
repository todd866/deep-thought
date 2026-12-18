import QuarterCircle

namespace DeepThought.QuarterSpeed
open DeepThought.QuarterCircle Real
noncomputable section

def x (A : M) := (A 0 0 + A 1 1 + A 2 2)/3
def y (A : M) := (A 0 1 + A 1 2 + A 2 0)/3
def z (A : M) := (A 0 2 + A 1 0 + A 2 1)/3
def u (A : M) := (2*x A-y A-z A)/2
def v (A : M) := √3 * (y A-z A)/2
def sq (A : M) : ℝ := ∑ i, ∑ j, (A i j)^2

theorem radius (A : M) (h : Rows A) :
    u A ^ 2 + v A ^ 2 = A.det + defect A := by
  rw [← decomposition _ h]
  change _ = (circ (x A) (y A) (z A)).det
  have e : z A = 1-x A-y A := by
    unfold x y z
    linarith [h 0,h 1,h 2]
  simp [u,v,Matrix.det_fin_three,circ,e,div_pow,mul_pow,Real.sq_sqrt]
  ring

theorem projection (B : M) : 2*(u B ^ 2 + v B ^ 2) ≤ sq B := by
  have h : 0 ≤ sq (B - avg B) := by
    unfold sq
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have d : sq B - 2*(u B ^ 2 + v B ^ 2) =
      sq (B - avg B) + (x B + y B + z B)^2 := by
    simp [sq,Fin.sum_univ_succ,avg,circ,u,v,x,y,z,div_pow,mul_pow,Real.sq_sqrt]
    ring
  exact sub_nonneg.mp (d.symm ▸ add_nonneg h (sq_nonneg _))

theorem velocity (A : ℝ → M) (B : M) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t) :
    HasDerivAt (fun s => u (A s)) (u B) t ∧ HasDerivAt (fun s => v (A s)) (v B) t := by
  have dx := (((h 0 0).add (h 1 1)).add (h 2 2)).div_const 3
  have dy := (((h 0 1).add (h 1 2)).add (h 2 0)).div_const 3
  have dz := (((h 0 2).add (h 1 0)).add (h 2 1)).div_const 3
  exact ⟨(((dx.const_mul 2).sub dy).sub dz).div_const 2,
    ((dy.sub dz).const_mul (√3)).div_const 2⟩

theorem angular (A : ℝ → M) (B : M) (r θ : ℝ → ℝ) (t dr ω c : ℝ)
    (rows : Rows (A t)) (cut : c ≤ (A t).det)
    (speed : ∀ i j, HasDerivAt (fun s => A s i j) (B i j) t)
    (hr : HasDerivAt r dr t) (ht : HasDerivAt θ ω t)
    (hu : ∀ᶠ s in nhds t, u (A s) = r s * cos (θ s))
    (hv : ∀ᶠ s in nhds t, v (A s) = r s * sin (θ s)) :
    2*c*ω^2 ≤ sq B := by
  obtain ⟨du,dv⟩ := velocity A B t speed
  have eu := du.unique ((hr.mul ht.cos).congr_of_eventuallyEq hu)
  have ev := dv.unique ((hr.mul ht.sin).congr_of_eventuallyEq hv)
  have e := radius (A t) rows
  rw [hu.self_of_nhds,hv.self_of_nhds] at e
  have nn : 0 ≤ defect (A t) := by unfold defect; positivity
  have low : c ≤ (r t)^2 := by
    have a : (r t)^2 = (A t).det + defect (A t) := by
      linear_combination e - (r t)^2 * (sin_sq_add_cos_sq (θ t))
    linarith
  have energy : u B ^ 2 + v B ^ 2 = dr^2 + (r t)^2 * ω^2 := by
    rw [eu,ev]
    linear_combination (dr^2 + (r t)^2*ω^2) * (sin_sq_add_cos_sq (θ t))
  apply le_trans _ (projection B)
  rw [energy]
  linarith [mul_le_mul_of_nonneg_right low (sq_nonneg ω),sq_nonneg dr]

theorem budget (A B : ℝ → M) (r θ dr ω : ℝ → ℝ) (a b c V : ℝ)
    (time : a < b) (cont : ContinuousOn θ (Set.Icc a b))
    (angle : ∀ t ∈ Set.Ioo a b, HasDerivAt θ (ω t) t)
    (rad : ∀ t ∈ Set.Ioo a b, HasDerivAt r (dr t) t)
    (speed : ∀ t ∈ Set.Ioo a b, ∀ i j, HasDerivAt (fun s => A s i j) (B t i j) t)
    (good : ∀ t ∈ Set.Ioo a b, Rows (A t) ∧ c ≤ (A t).det ∧ sq (B t) ≤ V^2)
    (polar : ∀ t ∈ Set.Ioo a b, u (A t) = r t * cos (θ t) ∧ v (A t) = r t * sin (θ t)) :
    2*c*(θ b - θ a)^2 ≤ V^2*(b-a)^2 := by
  obtain ⟨t,h,e⟩ := exists_hasDerivAt_eq_slope θ ω time cont angle
  obtain ⟨rows,cut,cap⟩ := good t h
  have q := angular A (B t) r θ t (dr t) (ω t) c rows cut (speed t h) (rad t h) (angle t h)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h) (fun s hs => (polar s hs).1))
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h) (fun s hs => (polar s hs).2))
  rw [e,div_pow,← mul_div_assoc] at q
  exact (div_le_iff₀ (pow_pos (sub_pos.mpr time) 2)).mp (q.trans cap)

def wheel (r t : ℝ) := circ ((1+2*r*cos t)/3)
  ((1-r*cos t+√3*r*sin t)/3) ((1-r*cos t-√3*r*sin t)/3)
def tangent (r t : ℝ) := circ ((-2*r*sin t)/3)
  ((r*sin t+√3*r*cos t)/3) ((r*sin t-√3*r*cos t)/3)

theorem wheelData (r t : ℝ) :
    Rows (wheel r t) ∧ u (wheel r t) = r*cos t ∧ v (wheel r t) = r*sin t ∧
      (wheel r t).det = r^2 ∧ sq (tangent r t) = 2*r^2 := by
  have h : Rows (wheel r t) := by
    intro i
    fin_cases i <;> simp [wheel,circ] <;> ring
  have a : u (wheel r t) = r*cos t := by simp [u,x,y,z,wheel,circ]; ring
  have b : v (wheel r t) = r*sin t := by
    simp [v,y,z,wheel,circ]
    linear_combination (r*sin t/3) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))
  refine ⟨h,a,b,?_,?_⟩
  · have e := radius _ h
    have d : defect (wheel r t) = 0 := by simp [defect,wheel,circ]; ring
    rw [a,b,d] at e
    linear_combination -e + r^2 * sin_sq_add_cos_sq t
  · simp [sq,Fin.sum_univ_succ,tangent,circ]
    linear_combination (2*r^2*cos t^2/3) * (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)) +
      2*r^2 * sin_sq_add_cos_sq t

theorem wheelNonneg (r t : ℝ) (hr : 0 ≤ r) (cap : r ≤ 1/2) :
    ∀ i j, 0 ≤ wheel r t i j := by
  have e : (√3*sin t)^2 = 3*(1-cos t^2) := by
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    linarith [sin_sq_add_cos_sq t]
  have p : cos t + √3*sin t ≤ 2 := by
    nlinarith [cos_le_one t,sq_nonneg (2*cos t-1)]
  have m : cos t - √3*sin t ≤ 2 := by
    nlinarith [cos_le_one t,sq_nonneg (2*cos t-1)]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [wheel,circ] <;>
    linarith [mul_le_mul_of_nonneg_left p hr,mul_le_mul_of_nonneg_left m hr,
      mul_le_mul_of_nonneg_left (neg_one_le_cos t) hr]

theorem wheelDerivative (r t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s => wheel r s i j) (tangent r t i j) t := by
  have a := (((Real.hasDerivAt_cos t).const_mul (2*r)).const_add 1).div_const 3
  have b := ((Real.hasDerivAt_cos t).const_mul r).const_sub 1
  have d := (Real.hasDerivAt_sin t).const_mul (√3*r)
  have f := (b.add d).div_const 3
  have g := (b.sub d).div_const 3
  have a' : HasDerivAt (fun s => (1+2*r*cos s)/3) ((-2*r*sin t)/3) t := by
    convert a using 1; ring
  have f' : HasDerivAt (fun s => (1-r*cos s+√3*r*sin s)/3)
      ((r*sin t+√3*r*cos t)/3) t := by convert f using 1; ring
  have g' : HasDerivAt (fun s => (1-r*cos s-√3*r*sin s)/3)
      ((r*sin t-√3*r*cos t)/3) t := by convert g using 1; ring
  fin_cases i <;> fin_cases j <;> first | exact a' | exact f' | exact g'

theorem ends (r : ℝ) : wheel r (2*π) = wheel r 0 ∧ wheel r π = wheel r (-π) := by
  simp [wheel]

theorem uniqueStep {c D a b : ℝ} (hc : 0 < c)
    (small : D < 2*c*π^2) (ha : 2*c*a^2 ≤ D) (hb : 2*c*b^2 ≤ D)
    (same : ∃ k : ℤ, a-b = k*(2*π)) : a = b := by
  have bound (x : ℝ) (h : 2*c*x^2 ≤ D) : -π < x ∧ x < π := by
    have e := lt_of_mul_lt_mul_left (h.trans_lt small) (by positivity : 0 ≤ 2*c)
    constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨k,hk⟩ := same
  have p := bound a ha
  have q := bound b hb
  have left : (-1:ℝ) < k := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*π)
    linarith
  have right : (k:ℝ) < 1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*π)
    linarith
  have kl : -1 < k := by exact_mod_cast left
  have kr : k < 1 := by exact_mod_cast right
  have z : k = 0 := by omega
  rw [z] at hk
  simpa [sub_eq_zero] using hk

end
end DeepThought.QuarterSpeed
