import SparseLaunch
import Mathlib.Analysis.ODE.Gronwall

namespace DeepThought.StationaryMinority
open Real Finset PopulationGain PopulationBudget TwinWindow
noncomputable section
variable {n : ℕ}

def mobile (i : Fin n) (x : ℝ) : Fin n → ℝ := fun j => if j = i then 0 else x
def gain (n : ℕ) (x : ℝ) := 1+cos x+(1-cos x)/n

theorem reading (i : Fin n) (x : ℝ) : C (mobile i x) = gain n x := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have e (j : Fin n) : cos (mobile i x j) = cos x + if j = i then 1-cos x else 0 := by
    by_cases h : j = i <;> simp [mobile,h]
  unfold C gain
  simp_rw [e]
  rw [sum_add_distrib]
  simp
  field_simp
  ring

private theorem control (hn : 2 ≤ (n:ℝ)) {r : ℝ} (p : 0 < r)
    (e : r^2*(n-1:ℝ) = n) (x : ℝ) :
    0 < gain n x ∧ gain n x ≤ 2 ∧ |r*gain n x-(1+cos x)| ≤ 6/n := by
  have np : 0 < (n:ℝ) := by linarith
  have l := neg_one_le_cos x
  have u := cos_le_one x
  have a : 0 < gain n x := by
    unfold gain
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-1 by linarith) (show 0 ≤ 1+cos x by linarith)]
  have b : gain n x ≤ 2 := by unfold gain; field_simp; nlinarith
  have w : 1 ≤ r := by
    by_contra! z
    nlinarith [mul_nonneg (show 0 ≤ 1-r^2 by nlinarith) (show 0 ≤ (n:ℝ)-1 by linarith)]
  have y : r-1 ≤ 2/n := by
    rw [le_div_iff₀ np]
    nlinarith [mul_le_mul_of_nonneg_right (show r ≤ r^2 by nlinarith)
      (show 0 ≤ (n:ℝ)-1 by linarith)]
  have m : 0 ≤ gain n x-(1+cos x) ∧ gain n x-(1+cos x) ≤ 2/n := by
    unfold gain
    rw [add_sub_cancel_left]
    exact ⟨div_nonneg (by linarith) np.le,div_le_div_of_nonneg_right (by linarith) np.le⟩
  refine ⟨a,b,abs_le.mpr ⟨?_,?_⟩⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr w) a.le,show 0 < 6/(n:ℝ) by positivity]
  · linarith [mul_le_mul y b a.le (by positivity),show 6/(n:ℝ) = 3*(2/n) by ring]

theorem track (hn : 2 ≤ (n:ℝ)) {r : ℝ} (p : 0 < r) (e : r^2*(n-1:ℝ) = n)
    (a : ℝ → ℝ) (z : a 0 = 0) (d : ∀ t, HasDerivAt a (r*gain n (a t)) t)
    {T : ℝ} (pt : 0 < T) : gain n (a T) ≤ 2/(1+T^2)+6*exp T/n := by
  let f := fun t => a t-angle t
  let g := fun t => r*gain n (a t)-speed t
  have D (t : ℝ) : HasDerivAt f (g t) t := (d t).sub (orbit t).1
  have c : Continuous f := continuous_iff_continuousAt.mpr fun t => (D t).continuousAt
  have b (t : ℝ) (h : t ∈ Set.Ico (0:ℝ) T) : ‖g t‖ ≤ 1*‖f t‖+6/n := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    unfold g f
    rw [(TwinPolynomial.phase t h.1).2.2]
    have u := abs_cos_sub_cos_le (a t) (angle t)
    have v := (control hn p e (a t)).2.2
    exact abs_le.mpr ⟨by linarith [(abs_le.mp u).1,(abs_le.mp v).1],
      by linarith [(abs_le.mp u).2,(abs_le.mp v).2]⟩
  have h := norm_le_gronwallBound_of_norm_deriv_right_le c.continuousOn
    (fun t _ => (D t).hasDerivWithinAt) (δ := 0) (by simp [f,z,angle]) b T ⟨pt.le,le_rfl⟩
  simp [Real.norm_eq_abs,f,gronwallBound] at h
  have u := (abs_le.mp ((abs_cos_sub_cos_le (a T) (angle T)).trans h)).2
  have q := (TwinPolynomial.phase T pt.le).2.2
  unfold speed at q
  have np : 0 < (n:ℝ) := by linarith
  have j : (1-cos (a T))/n ≤ 6/n :=
    div_le_div_of_nonneg_right (by linarith [neg_one_le_cos (a T)]) np.le
  unfold gain
  linarith [show 6*exp T/(n:ℝ) = 6/n*(exp T-1)+6/n by ring]

theorem trajectory (i : Fin n) (hn : 2 ≤ (n:ℝ)) :
    ∃ (s : Flow n) (a : ℝ → ℝ) (r : ℝ), C (s.a 0) = 2 ∧ P (s.v 0) = n*C (s.a 0)^2 ∧
      0 < r ∧ r^2*(n-1:ℝ) = n ∧ a 0 = 0 ∧ (∀ t, HasDerivAt a (r*gain n (a t)) t) ∧
      ∀ t, s.a t i = 0 ∧ C (s.a t) = gain n (a t) ∧ 0 < gain n (a t) := by
  have np : 0 < (n:ℝ) := by linarith
  have m : 0 < (n:ℝ)-1 := by linarith
  let r := √((n:ℝ)/(n-1:ℝ))
  have p : 0 < r := by unfold r; positivity
  have e : r^2*(n-1:ℝ) = n := by
    unfold r
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ m.ne']
  let v := fun x => r*gain n x
  obtain ⟨a,z,d⟩ := SparseLaunch.positive_run v (by unfold v gain; fun_prop) r p
    (fun x => mul_pos p (control hn p e x).1)
    (fun x => by unfold v; linarith [mul_le_mul_of_nonneg_left (control hn p e x).2.1 p.le])
  have dv (t : ℝ) : HasDerivAt (fun u => v (a u)) (-C (mobile i (a t))*sin (a t)) t := by
    have f := (d t).cos
    convert ((f.const_add 1).add ((f.const_sub 1).div_const (n:ℝ))).const_mul r using 1
    · rfl
    rw [reading]
    unfold v
    field_simp
    linarith only [congrArg (fun y => y*gain n (a t)*sin (a t)) e]
  let s : Flow n := {
    a := fun t => mobile i (a t)
    v := fun t => mobile i (v (a t))
    da := by
      intro t j
      by_cases h : j = i
      · simpa [mobile,h] using hasDerivAt_const t (0:ℝ)
      · simpa [mobile,h] using d t
    dv := by
      intro t j
      by_cases h : j = i
      · simpa [mobile,h] using hasDerivAt_const t (0:ℝ)
      · simpa [mobile,h] using dv t }
  have st : C (s.a 0) = 2 := by
    change C (mobile i (a 0)) = _
    norm_num [reading,z,gain]
  refine ⟨s,a,r,st,?_,p,e,z,d,fun t => ⟨by simp [s,mobile],reading i (a t),(control hn p e _).1⟩⟩
  · rw [st]
    have E (j : Fin n) : s.v 0 j ^ 2 = (2*r)^2 - if j=i then (2*r)^2 else 0 := by
      by_cases h : j = i <;> norm_num [s,mobile,h,v,z,gain]; ring
    unfold P
    simp_rw [E]
    rw [sum_sub_distrib]
    simp
    linarith

theorem family_trace (i : Fin n) (hn : 2 ≤ (n:ℝ)) :
    ∃ s : Flow n, C (s.a 0) = 2 ∧ P (s.v 0) = n*C (s.a 0)^2 ∧
      ∀ T : ℝ, 0 < T → s.a T i = 0 ∧ C (s.a T) ≤ 2/(1+T^2)+6*exp T/n := by
  obtain ⟨s,a,r,st,init,p,e,z,d,h⟩ := trajectory i hn
  refine ⟨s,st,init,fun T pt => ⟨(h T).1,?_⟩⟩
  rw [(h T).2.1]
  exact track hn p e a z d pt

theorem family (i : Fin n) (hn : 2 ≤ (n:ℝ)) {T : ℝ} (pt : 0 < T) :
    ∃ s : Flow n, C (s.a 0) = 2 ∧ P (s.v 0) = n*C (s.a 0)^2 ∧
      s.a T i = 0 ∧ C (s.a T) ≤ 2/(1+T^2)+6*exp T/n := by
  obtain ⟨s,z,e,h⟩ := family_trace i hn
  exact ⟨s,z,e,h T pt⟩

private theorem scale {K α A B R : ℝ} (hk : 0 < K) (ha : 1 < α)
    (pa : 0 < A) (pb : 0 < B) (pr : 0 < R) :
    ∃ k : ℕ, R < (k:ℝ) ∧ K*(B/k)^α < A/k := by
  have h : 0 < α-1 := by linarith
  obtain ⟨k,l⟩ := exists_nat_gt (max R ((K*B^α/A)^((α-1)⁻¹)))
  obtain ⟨a,b⟩ := max_lt_iff.mp l
  have p := pr.trans a
  refine ⟨k,a,?_⟩
  have r := Real.rpow_lt_rpow (by positivity) b h
  rw [Real.rpow_inv_rpow (by positivity) h.ne',Real.rpow_sub p,Real.rpow_one,
    div_lt_div_iff₀ pa p] at r
  rw [Real.div_rpow pb.le p.le]
  field_simp
  linarith

def observed (T c : ℝ) :=
  if T < 1/2 then budget T c else (1+T^2-2/c)/T

theorem cap {T c E : ℝ} (pt : 0 < T) (pe : 0 < E)
    (l : 2/(1+T^2) ≤ c) (u : c ≤ 2/(1+T^2)+E) :
    observed T c ≤ 4*T*(1+T^2)^2*E := by
  have p : 0 < c := lt_of_lt_of_le (by positivity) l
  rw [div_le_iff₀ (by positivity)] at l
  have d : 0 ≤ 1+T^2-2/c := by
    rw [sub_nonneg,div_le_iff₀ p]
    linarith
  have m : 1+T^2-2/c ≤ (1+T^2)^2*E := by
    rw [sub_le_comm,le_div_iff₀ p]
    have w : c-E ≤ 2/(1+T^2) := by linarith
    rw [le_div_iff₀ (by positivity)] at w
    linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ (1+T^2)*E by positivity),
      show 0 < (1+T^2)*E by positivity]
  have a : observed T c ≤ 4*T*(1+T^2-2/c) := by
    unfold observed
    split
    · exact le_rfl
    · rw [div_le_iff₀ pt]
      nlinarith [mul_nonneg d (show 0 ≤ 4*T^2-1 by nlinarith)]
  exact a.trans (by linarith [mul_le_mul_of_nonneg_left m (show 0 ≤ 4*T by positivity)])

/-- Both proposed superlinear bounds fail on the same critical trajectory. -/
theorem sharp {T K α : ℝ} (pt : 0 < T) (hk : 0 < K) (ha : 1 < α) :
    ∃ (N : ℕ) (s : Flow N), 0 < N ∧ C (s.a 0) = 2 ∧ P (s.v 0) = N*C (s.a 0)^2 ∧
      K*(observed T (C (s.a T)))^α < spread s T ∧
      K*(∫ x in (0:ℝ)..T, spread s x)^α < spread s T := by
  let d := T^2/(1+T^2)
  have pd : 0 < d := by unfold d; positivity
  let B := 4*T*(1+T^2)^2*(6*exp T)
  obtain ⟨k,hk0,sk⟩ := scale hk ha (sq_pos_of_pos pd)
    (show 0 < B by unfold B; positivity) (show 0 < 2+6*exp T/d by positivity)
  have k2 : 2 ≤ (k:ℝ) := by linarith [show 0 < 6*exp T/d by positivity]
  have kp : 0 < (k:ℝ) := by linarith
  have kn : 0 < k := by exact_mod_cast kp
  let i : Fin k := ⟨0,kn⟩
  obtain ⟨s,z,init,still,u⟩ := family i k2 pt
  have e : 6*exp T/k ≤ d := by
    rw [div_le_iff₀ kp]
    have h : 6*exp T/d ≤ k := by linarith
    rw [div_le_iff₀ pd] at h
    linarith
  have l : d ≤ 2-C (s.a T) := by
    have a : 2/(1+T^2)+2*d = 2 := by unfold d; field_simp
    linarith
  have low : d^2/k ≤ spread s T := by
    apply div_le_div_of_nonneg_right _ kp.le
    have h : (cos (s.a T i)-(C (s.a T)-1))^2 ≤ variance (s.a T) :=
      Finset.single_le_sum (f := fun j => (cos (s.a T j)-(C (s.a T)-1))^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [still,cos_zero] at h
    nlinarith [pow_le_pow_left₀ pd.le l 2]
  have obs : observed T (C (s.a T)) ≤ B/k := by
    apply (cap pt (by positivity) (PopulationWindow.population kn s init z T pt.le) u).trans
    unfold B
    exact le_of_eq (by ring)
  have hi : (∫ x in (0:ℝ)..T, spread s x) ≤ observed T (C (s.a T)) := by
    unfold observed
    conv_rhs => rw [← add_zero (C (s.a T))]
    split
    · exact noisy s kn init z (y := C (s.a T)) (e := 0) pt.le (by simp)
    · exact long_window s kn init z (y := C (s.a T)) (e := 0) (by linarith) (by simp)
  have ip : 0 ≤ ∫ x in (0:ℝ)..T, spread s x :=
    intervalIntegral.integral_nonneg pt.le (fun x _ => by unfold spread variance; positivity)
  have fail (x : ℝ) (p : 0 ≤ x) (b : x ≤ B/k) : K*x^α < spread s T :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow p b (by linarith)) hk.le)
      (sk.trans_le low)
  exact ⟨k,s,kn,z,init,fail _ (ip.trans hi) obs,fail _ ip (hi.trans obs)⟩

end
end DeepThought.StationaryMinority
