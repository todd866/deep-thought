import PopulationPeak
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Real.Pi.Bounds

namespace DeepThought.SparseLaunch
open Real Finset PopulationGain PopulationBudget
noncomputable section

/-- A positive bounded speed admits a global strictly increasing trajectory. -/
theorem positive_run (v : ℝ → ℝ) (c : Continuous v) (m : ℝ) (p : 0 < m)
    (lo : ∀ x, 0 < v x) (hi : ∀ x, v x ≤ 2*m) :
    ∃ a : ℝ ≃o ℝ, a 0 = 0 ∧ ∀ t, HasDerivAt a (v (a t)) t := by
  let f := fun x => (v x)⁻¹
  have vp := lo
  have cf : Continuous f := c.inv₀ (fun x => (vp x).ne')
  let F := fun t => ∫ x in (0:ℝ)..t, f x
  have z : F 0 = 0 := by simp [F]
  have d (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 x)
      cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have diff {a b : ℝ} (h : a < b) : b-a ≤ 2*m*(F b-F a) := by
    obtain ⟨x,_,e⟩ := exists_hasDerivAt_eq_slope F f h cont.continuousOn (fun t _ => d t)
    have u : 1/(2*m) ≤ f x := by
      unfold f
      rw [← one_div]
      exact one_div_le_one_div_of_le (vp x) (hi x)
    rw [e,le_div_iff₀ (sub_pos.mpr h),div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at u
    linarith
  have mono : StrictMono F := by
    intro a b h
    by_contra! bad
    linarith [diff h,mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.mpr bad)]
  have onto : Function.Surjective F := by
    intro y
    let r := 2*m*(|y|+1)
    have rp : 0 < r := by unfold r; positivity
    have l : F (-r) ≤ y := by
      apply (mul_le_mul_iff_right₀ p).mp
      have h := diff (neg_lt_zero.mpr rp)
      rw [z] at h
      unfold r at *
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs y) p.le]
    have u : y ≤ F r := by
      apply (mul_le_mul_iff_right₀ p).mp
      have h := diff rp
      rw [z] at h
      unfold r at *
      linarith [mul_le_mul_of_nonneg_left (le_abs_self y) p.le]
    obtain ⟨x,_,e⟩ := intermediate_value_Icc (show -r ≤ r by linarith) cont.continuousOn
      (show y ∈ Set.Icc (F (-r)) (F r) from ⟨l,u⟩)
    exact ⟨x,e⟩
  let G := StrictMono.orderIsoOfSurjective F mono onto
  refine ⟨G.symm, G.symm_apply_eq.mpr z.symm, fun t => ?_⟩
  have h := HasDerivAt.of_local_left_inverse (G.symm.continuous.continuousAt (x := t))
    (d (G.symm t)) (inv_ne_zero (vp _).ne')
    (Filter.Eventually.of_forall fun y => G.apply_symm_apply y)
  simpa [f] using h

theorem run (v : ℝ → ℝ) (c : Continuous v) (m : ℝ) (p : 0 < m)
    (lo : ∀ x, m ≤ v x) (hi : ∀ x, v x ≤ 2*m) :
    ∃ a : ℝ ≃o ℝ, a 0 = 0 ∧ ∀ t, HasDerivAt a (v (a t)) t :=
  positive_run v c m p (fun x => p.trans_le (lo x)) hi

variable {n : ℕ}

def one (i : Fin n) (x : ℝ) : Fin n → ℝ := fun j => if j = i then x else 0

theorem reading (i : Fin n) (x : ℝ) :
    C (one i x) = 2+(cos x-1)/n := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have e (j : Fin n) : cos (one i x j) = 1 + if j = i then cos x-1 else 0 := by
    by_cases h : j = i <;> simp [one,h]
  unfold C
  simp_rw [e]
  rw [sum_add_distrib]
  simp
  field_simp
  ring

theorem sparsePath (i : Fin n) (m : ℝ) (hm : 2 ≤ m) (hn : (n:ℝ) = m^2) :
    ∃ (s : Flow n) (T : ℝ), s.a 0 = one i 0 ∧ s.v 0 = one i (2*m) ∧
      (∀ t, ∃ x, s.a t = one i x) ∧ C (s.a 0) = 2 ∧ P (s.v 0) = n*C (s.a 0)^2 ∧
      0 < T ∧ T ≤ 2/m ∧ s.a T = one i (π/2) := by
  have p : 0 < m := by linarith
  let v := fun x : ℝ => m*(2+(cos x-1)/m^2)
  have lo (x : ℝ) : m ≤ v x := by
    have h : -1 ≤ (cos x-1)/m^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [neg_one_le_cos x]
    unfold v
    nlinarith
  have hi (x : ℝ) : v x ≤ 2*m := by
    have h := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (cos_le_one x)) (sq_nonneg m)
    unfold v
    nlinarith
  obtain ⟨a,z,d⟩ := run v (by unfold v; fun_prop) m p lo hi
  have dv (t : ℝ) : HasDerivAt (fun u => v (a u)) (-C (one i (a t))*sin (a t)) t := by
    convert ((((d t).cos.sub_const 1).div_const (m^2)).const_add 2).const_mul m using 1
    rw [reading,hn]
    unfold v
    field_simp
  let s : Flow n := {
    a := fun t => one i (a t)
    v := fun t => one i (v (a t))
    da := by
      intro t j
      by_cases h : j = i
      · simpa [one,h] using d t
      · simpa [one,h] using hasDerivAt_const t (0:ℝ)
    dv := by
      intro t j
      by_cases h : j = i
      · simpa [one,h] using dv t
      · simpa [one,h] using hasDerivAt_const t (0:ℝ) }
  let T := a.symm (π/2)
  have e : a T = π/2 := a.apply_symm_apply _
  have pt : 0 < T := by apply a.lt_iff_lt.mp; rw [z,e]; positivity
  refine ⟨s,T,?_,?_,fun t => ⟨a t,rfl⟩,?_,?_,pt,?_,by change one i (a T) = _; rw [e]⟩
  · change one i (a 0) = _
    rw [z]
  · change one i (v (a 0)) = _
    simp [v,z,mul_comm]
  · change C (one i (a 0)) = _
    simp [reading,z]
  · change P (one i (v (a 0))) = _ * C (one i (a 0))^2
    rw [reading,z,hn]
    simp [P,one,v,ite_pow]
    ring
  · obtain ⟨x,_,h⟩ := exists_hasDerivAt_eq_slope a (fun u => v (a u)) pt
      a.continuous.continuousOn (fun u _ => d u)
    rw [e,z,sub_zero,sub_zero] at h
    have r := lo (a x)
    rw [h, le_div_iff₀ pt] at r
    rw [le_div_iff₀ p]
    linarith [pi_lt_four]

theorem sparse (i : Fin n) (m : ℝ) (hm : 2 ≤ m) (hn : (n:ℝ) = m^2) :
    ∃ (s : Flow n) (T : ℝ), C (s.a 0) = 2 ∧ P (s.v 0) = n*C (s.a 0)^2 ∧
      0 < T ∧ T ≤ 2/m ∧ s.a T = one i (π/2) := by
  obtain ⟨s,T,_,_,_,h⟩ := sparsePath i m hm hn
  exact ⟨s,T,h⟩

/-- A sparse trace stays inside a narrow interval for all times. -/
theorem sparseBand (i : Fin n) (s : Flow n) (h : ∀ t, ∃ x, s.a t = one i x) (t : ℝ) :
    2 - 2/(n:ℝ) ≤ C (s.a t) ∧ C (s.a t) ≤ 2 := by
  obtain ⟨x,hx⟩ := h t
  rw [hx, reading]
  have p : 0 ≤ (n:ℝ) := by positivity
  constructor
  · have e := div_le_div_of_nonneg_right (show (-2:ℝ) ≤ cos x-1 by
      linarith [neg_one_le_cos x]) p
    rw [neg_div] at e
    linarith
  · exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (cos_le_one x)) p)

/-- q is the mass paired at both nonzero speeds. -/
def pairCost (a b q : ℝ) :=
  (4/a^2-q)*a^2 + (4/b^2-q)*b^2 + q*(a-b)^2

theorem optimalCost {a b q : ℝ} (pa : 0 < a) (ab : a ≤ b)
    (hq : q ≤ 4/b^2) :
    pairCost a b (4/b^2) = 8*(1-a/b) ∧
    pairCost a b (4/b^2) ≤ pairCost a b q := by
  have pb := pa.trans_le ab
  unfold pairCost
  constructor
  · field_simp
    ring
  · linarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ a*b by positivity)]

theorem sameRecord {k : ℕ} (i : Fin n) (j : Fin k) (le : n ≤ k)
    (s : Flow n) (r : Flow k) (hs : ∀ t, ∃ x, s.a t = one i x)
    (hr : ∀ t, ∃ x, r.a t = one j x) (t : ℝ) :
    |C (s.a t) - C (r.a t)| ≤ 2/(n:ℝ) := by
  obtain ⟨a,b⟩ := sparseBand i s hs t
  obtain ⟨c,d⟩ := sparseBand j r hr t
  have p : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have u := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num) p
    (show (n:ℝ) ≤ k by exact_mod_cast le)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem scale {K α : ℝ} (hk : 0 < K) (ha : 2/3 < α) :
    ∃ k : ℕ, 4 < (k:ℝ) ∧ K*(32/(k:ℝ)^3)^α < 1/(4*(k:ℝ)^2) := by
  have h : 0 < 3*α-2 := by linarith
  obtain ⟨k,l⟩ := exists_nat_gt (max 4 ((4*K*(32:ℝ)^α)^((3*α-2)⁻¹)))
  obtain ⟨a,b⟩ := max_lt_iff.mp l
  have p : 0 < (k:ℝ) := by linarith
  refine ⟨k,a,?_⟩
  have r := Real.rpow_lt_rpow (by positivity) b h
  rw [Real.rpow_inv_rpow (by positivity) h.ne',Real.rpow_sub p,
    show (3:ℝ)*α = ((3:ℕ):ℝ)*α by norm_num,Real.rpow_natCast_mul p.le,
    Real.rpow_two,lt_div_iff₀ (by positivity)] at r
  rw [Real.div_rpow (by norm_num) (by positivity)]
  field_simp
  linarith

/-- No larger power works uniformly over population sizes and observation times. -/
theorem sharp {K α : ℝ} (hk : 0 < K) (ha : 2/3 < α) :
    ∃ (N : ℕ) (s : Flow N) (T : ℝ), 0 < N ∧ 0 < T ∧ T < 1/2 ∧
      C (s.a 0) = 2 ∧ P (s.v 0) = N*C (s.a 0)^2 ∧
      K*(budget T (C (s.a T)))^α < spread s T := by
  obtain ⟨k,hk4,hscale⟩ := scale hk ha
  have p : 0 < (k:ℝ) := by linarith
  have kn : 0 < k := by exact_mod_cast p
  have hn : 0 < k^2 := by positivity
  let i : Fin (k^2) := ⟨0,hn⟩
  obtain ⟨s,T,z,init,pt,tu,eq⟩ := sparse i k (by linarith) (by push_cast; rfl)
  have half : T < 1/2 := tu.trans_lt (by rw [div_lt_iff₀ p]; linarith)
  refine ⟨k^2,s,T,hn,pt,half,z,init,?_⟩
  have low := PopulationWindow.population hn s init z T pt.le
  have c : 0 < C (s.a T) := lt_of_lt_of_le (by positivity) low
  have b : 0 ≤ budget T (C (s.a T)) := by
    apply mul_nonneg (by positivity)
    rw [sub_nonneg,div_le_iff₀ c]
    linarith [(div_le_iff₀ (by positivity)).mp low]
  have u : budget T (C (s.a T)) ≤ 32/(k:ℝ)^3 := by
    have q : 1 ≤ 2/C (s.a T) := by rw [le_div_iff₀ c]; linarith [(range_gain hn (s.a T)).2]
    calc
      _ ≤ 4*T*T^2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ 4*(2/(k:ℝ))*(2/(k:ℝ))^2 := by gcongr
      _ = _ := by field_simp; ring
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow b u (by linarith : 0 ≤ α)) hk.le)
  apply hscale.trans_le
  have term : (cos (s.a T i)-(C (s.a T)-1))^2 ≤ variance (s.a T) :=
    Finset.single_le_sum (f := fun j => (cos (s.a T j)-(C (s.a T)-1))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have v : 1/4 ≤ variance (s.a T) := by
    apply le_trans _ term
    rw [eq,reading,show one i (π/2) i = π/2 by simp [one],cos_pi_div_two,Nat.cast_pow]
    have a : -(1/2:ℝ) ≤ (0-1)/(k:ℝ)^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  unfold spread
  rw [Nat.cast_pow]
  field_simp
  linarith

theorem integral_sharp {K α : ℝ} (hk : 0 < K) (ha : 2/3 < α) :
    ∃ (N : ℕ) (s : Flow N) (T : ℝ), 0 < N ∧ 0 < T ∧ T < 1/2 ∧
      C (s.a 0) = 2 ∧ P (s.v 0) = N*C (s.a 0)^2 ∧
      K*(∫ x in (0:ℝ)..T, spread s x)^α < spread s T := by
  obtain ⟨N,s,T,hn,pt,ht,z,init,h⟩ := sharp hk ha
  refine ⟨N,s,T,hn,pt,ht,z,init,lt_of_le_of_lt ?_ h⟩
  have lo : 0 ≤ ∫ x in (0:ℝ)..T, spread s x :=
    intervalIntegral.integral_nonneg pt.le (fun x _ => by unfold spread variance; positivity)
  have up := PopulationBudget.interval s hn init z le_rfl pt.le
  rw [show budget 0 (C (s.a 0)) = 0 by simp [budget],sub_zero] at up
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow lo up (by linarith)) hk.le

end
end DeepThought.SparseLaunch
