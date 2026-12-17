import TwinHorizon

namespace DeepThought.TwinPolynomial
open Real TwinEscape TwinWindow TwinHorizon
noncomputable section

theorem pos (s : Run) : 0 < excess s := by unfold excess; nlinarith [s.fast]

theorem phase (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ angle t ∧ angle t < π ∧ speed t = 1 + cos (angle t) := by
  unfold angle speed
  refine ⟨mul_nonneg (by norm_num) (arctan_nonneg.mpr ht),
    by linarith [arctan_lt_pi_div_two t],?_⟩
  rw [cos_two_mul,cos_arctan,div_pow,Real.sq_sqrt (by positivity)]
  ring

theorem slack (t : ℝ) (ht : 0 ≤ t) : 2 ≤ (π-angle t)*(1+t) := by
  have h := (abs_le.mp (abs_cos_sub_cos_le (arctan t) (π/2))).2
  rw [cos_pi_div_two,sub_zero,cos_arctan,abs_of_neg (sub_neg.mpr (arctan_lt_pi_div_two t))] at h
  have l : √(1+t^2) ≤ 1+t := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  have b := (one_div_le_one_div_of_le (by positivity) l).trans h
  rw [div_le_iff₀ (by positivity : 0 < 1+t)] at b
  unfold angle
  linarith

theorem correction (s : Run) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ s.v t-(1+cos (s.a t)) ∧ s.v t-(1+cos (s.a t)) ≤ √(excess s) := by
  have h := speed_floor s t ht
  have p := sqrt_pos.mpr (pos s)
  have e := conserved s t
  constructor
  · nlinarith [pos s]
  · have q : 0 ≤ 1+cos (s.a t) := by linarith [neg_one_le_cos (s.a t)]
    by_contra! k
    have l : √(excess s)+(1+cos (s.a t)) < s.v t := by linarith
    nlinarith [sq_sqrt (pos s).le,mul_nonneg p.le q,
      pow_lt_pow_left₀ l (add_nonneg p.le q) (by decide : (2:ℕ) ≠ 0)]

theorem increasing (s : Run) : MonotoneOn s.a (Set.Ici 0) := by
  have ca : Differentiable ℝ s.a := fun x => (s.da x).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici _) ca.continuous.continuousOn ca.differentiableOn
  intro x hx
  rw [(s.da x).deriv]
  exact (sqrt_nonneg _).trans (speed_floor s x (interior_subset hx))

theorem local_rate (s : Run) (x : ℝ) (hx : 0 ≤ x) (top : s.a x ≤ π) :
    2*(s.a x-angle x)*(s.v x-speed x)*(1+x)-(s.a x-angle x)^2 ≤
    excess s*(1+x)^2 := by
  obtain ⟨h0,h1,h2⟩ := phase x hx
  have h3 : 0 ≤ s.a x := by
    rw [← s.start]; exact increasing s (show (0:ℝ) ≤ 0 from le_rfl) hx hx
  have sign : (s.a x-angle x)*(cos (s.a x)-cos (angle x)) ≤ 0 := by
    rcases le_total (s.a x) (angle x) with l|l
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l)
        (sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi h3 h1.le l))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l)
        (sub_nonpos.mpr (cos_le_cos_of_nonneg_of_le_pi h0 top l))
  have y := correction s x hx
  have a : (s.v x-(1+cos (s.a x)))^2 ≤ excess s := by
    nlinarith [sq_le_sq₀ y.1 (sqrt_nonneg (excess s)) |>.mpr y.2, sq_sqrt (pos s).le]
  rw [h2]
  linarith only [mul_nonpos_of_nonpos_of_nonneg sign (show 0 ≤ 1+x by linarith),
    mul_le_mul_of_nonneg_right a (sq_nonneg (1+x)),
    sq_nonneg ((s.a x-angle x)-(s.v x-(1+cos (s.a x)))*(1+x))]

theorem before (s : Run) (t : ℝ) (ht : 0 ≤ t) (top : s.a t ≤ π) :
    (s.a t-angle t)^2 ≤ excess s*t*(1+t) := by
  let f := fun x => (s.a x-angle x)^2/(1+x)
  have d (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f
      ((2*(s.a x-angle x)*(s.v x-speed x)*(1+x)-(s.a x-angle x)^2)/(1+x)^2) x := by
    convert (((s.da x).sub (orbit x).1).pow 2).div ((hasDerivAt_id' x).const_add 1)
      (by change 1+x ≠ 0; linarith) using 1
    simp
  rcases ht.eq_or_lt with z|p
  · subst t; simp [s.start,angle]
  have c : ContinuousOn f (Set.Icc 0 t) := fun x hx => (d x hx.1).continuousAt.continuousWithinAt
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f (deriv f) p c
    (fun x hx => (d x hx.1.le).differentiableAt.hasDerivAt)
  have b := local_rate s x hx.1.le ((increasing s hx.1.le ht hx.2.le).trans top)
  have xp := hx.1
  have r := (div_le_iff₀ (by positivity : 0 < (1+x)^2)).mpr b
  rw [← (d x hx.1.le).deriv,e,show f 0 = 0 by simp [f,s.start,angle],sub_zero,sub_zero,
    div_le_iff₀ p] at r
  exact (div_le_iff₀ (by positivity : 0 < 1+t)).mp r

theorem stays (s : Run) (H : ℝ) (hH : 0 ≤ H) (small : excess s*(1+H)^4 ≤ 1) :
    s.a H < π := by
  by_contra! bad
  have c : Continuous s.a := continuous_iff_continuousAt.mpr fun x => (s.da x).continuousAt
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc hH c.continuousOn
    (show π ∈ Set.Icc (s.a 0) (s.a H) from ⟨by rw [s.start]; exact pi_pos.le,bad⟩)
  have p := ht.1
  have b := before s t p e.le
  rw [e] at b
  have z := pos s
  have u : 4 ≤ (π-angle t)^2*(1+t)^2 := by
    rw [← mul_pow]
    exact (show (4:ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) (slack t p) 2)
  have v : excess s*t*(1+t)*(1+t)^2 ≤ excess s*(1+H)^4 := by
    calc
      _ ≤ excess s*(1+H)*(1+H)*(1+H)^2 := by have := ht.2; gcongr; linarith
      _ = _ := by ring
  linarith [mul_le_mul_of_nonneg_right b (sq_nonneg (1+t))]

theorem fits (s : Run) (H : ℝ) (hH : 0 ≤ H) (small : excess s*(1+H)^4 ≤ 1) :
    Fits (pair s) H (10*excess s*(1+H)^2) := by
  rintro t ⟨ht,hi⟩
  have h := (increasing s ht hH hi).trans (stays s H hH small).le
  have z := pos s
  have b : (s.a t-angle t)^2 ≤ excess s*(1+H)^2 := by
    apply (before s t ht h).trans
    rw [sq,← mul_assoc]
    gcongr; linarith
  have d := correction s t ht
  have l : (s.v t-(1+cos (s.a t)))^2 ≤ excess s :=
    (sq_le_sq₀ d.1 (sqrt_nonneg _ ) |>.mpr d.2).trans (sq_sqrt z.le).le
  have k := sq_le_sq.mpr (abs_cos_sub_cos_le (s.a t) (angle t))
  have a : excess s ≤ excess s*(1+H)^2 :=
    le_mul_of_one_le_right z.le (by nlinarith)
  simp only [err,pair,ref,(phase t ht).2.2]
  linarith only [a,b,l,k,sq_nonneg ((s.v t-(1+cos (s.a t)))-(cos (s.a t)-cos (angle t)))]

theorem family (H δ : ℝ) (hH : 0 ≤ H) (p : 0 < δ) (small : δ*(1+H)^4 ≤ 1) :
    ∃ s : Run, excess s = δ ∧ Fits (pair s) H (10*δ*(1+H)^2) ∧
      ∀ L ≥ H, ∃ t > L, distance (pair s) t = 16+4*δ := by
  have hu : 2 < √(4+δ) := by
    nlinarith [sqrt_nonneg (4+δ),sq_sqrt (show 0 ≤ 4+δ by linarith)]
  obtain ⟨s,hs⟩ := TwinLaunch.launch _ hu
  have e : excess s = δ := by
    rw [excess,hs,sq_sqrt (by positivity)]
    ring
  refine ⟨s,e,?_,?_⟩
  · rw [← e]
    exact fits s H hH (by rwa [e])
  · intro L hL
    rw [← e]
    exact returns s L (hH.trans hL)

theorem necessary (s : Run) (H B : ℝ) (hH : 0 < H) (fit : Fits (pair s) H B)
    (prec : B ≤ π^2) : excess s*H^4 < (π*(1+π^2/2))^4 := by
  let r := √(√(excess s))
  have hr : 0 < r := sqrt_pos.mpr (sqrt_pos.mpr (pos s))
  have e : r^2 = √(excess s) := sq_sqrt (sqrt_nonneg _)
  let f := fun t => arctan ((s.a t-π)/r)
  have d (t : ℝ) : HasDerivAt f (1/(1+((s.a t-π)/r)^2)*(s.v t/r)) t :=
    (((s.da t).sub_const π).div_const r).arctan
  have c : Continuous f := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  obtain ⟨x,hx,dx⟩ := exists_hasDerivAt_eq_slope f (deriv f) hH c.continuousOn
    (fun t _ => (d t).differentiableAt.hasDerivAt)
  rw [(d x).deriv,sub_zero] at dx
  have l : 0 ≤ s.a x := by
    rw [← s.start]; exact increasing s (show (0:ℝ) ≤ 0 from le_rfl) hx.1.le hx.1.le
  have u : s.a x ≤ 2*π := by
    have h := fit x ⟨hx.1.le,hx.2.le⟩
    simp only [err,pair,ref] at h
    have a := (phase x hx.1.le).2.1
    by_contra! k
    nlinarith [sq_nonneg (s.v x-speed x),sq_nonneg (-s.v x- -speed x),
      sq_nonneg (-s.a x- -angle x),pow_lt_pow_left₀ (show π < s.a x-angle x by linarith)
        pi_pos.le (by decide : (2:ℕ) ≠ 0)]
  have b := Real.cos_le_one_sub_mul_cos_sq
    (show |s.a x-π| ≤ π by rw [abs_le]; constructor <;> linarith)
  rw [cos_sub_pi] at b
  have k : (s.a x-π)^2 ≤ π^2/2*s.v x := by
    field_simp at b
    linarith [mul_nonneg (sq_nonneg π) (correction s x hx.1.le).1]
  have y : r/(1+π^2/2) ≤ (f H-f 0)/H := by
    rw [← dx]
    have q : 0 < 1+((s.a x-π)/r)^2 := by positivity
    rw [one_div,← div_eq_inv_mul,div_le_div_iff₀ (by positivity) q]
    field_simp
    linarith [speed_floor s x hx.1.le]
  have g : f H-f 0 < π := by
    unfold f
    linarith [arctan_lt_pi_div_two ((s.a H-π)/r),neg_pi_div_two_lt_arctan ((s.a 0-π)/r)]
  rw [div_le_div_iff₀ (by positivity) hH] at y
  have z := y.trans_lt (mul_lt_mul_of_pos_right g (by positivity : 0 < 1+π^2/2))
  rw [show excess s = r^4 by rw [show r^4 = (r^2)^2 by ring,e,sq_sqrt (pos s).le],← mul_pow]
  exact pow_lt_pow_left₀ z (by positivity) (by decide)

end
end DeepThought.TwinPolynomial
