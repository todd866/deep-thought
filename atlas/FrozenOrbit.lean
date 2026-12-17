import FrozenLimit

namespace DeepThought.FrozenOrbit
open Real PopulationGain StationaryMinority FrozenLimit
noncomputable section
variable {n : ℕ}

private theorem oscillator {m : ℝ} (p : 0 < m) (y v : ℝ → ℝ)
    (z : y 0 = 0) (w : v 0 = 0) (dy : ∀ t, HasDerivAt y (v t) t)
    (dv : ∀ t, HasDerivAt v (2-4*y t/m) t) (t : ℝ) :
    y t = m*sin (t/√m)^2 := by
  let f := fun x => m*sin (x/√m)^2
  let g := fun x => √m*sin (2*(x/√m))
  have q := sqrt_pos.mpr p
  have df (x : ℝ) : HasDerivAt f (g x) x := by
    convert ((((hasDerivAt_id' x).div_const (√m)).sin).pow 2).const_mul m using 1
    unfold g
    rw [sin_two_mul]
    norm_num
    field_simp
    nlinarith only [congrArg (fun u => u*sin (x/√m)*cos (x/√m)) (sq_sqrt p.le)]
  have dg (x : ℝ) : HasDerivAt g (2-4*f x/m) x := by
    convert ((((hasDerivAt_id' x).div_const (√m)).const_mul 2).sin).const_mul (√m) using 1
    unfold f
    rw [cos_two_mul]
    field_simp
    nlinarith [sin_sq_add_cos_sq (x/√m)]
  let E := fun x => m*(v x-g x)^2+4*(y x-f x)^2
  have d (x : ℝ) : HasDerivAt E 0 x := by
    convert ((((dv x).sub (dg x)).pow 2).const_mul m).add
      ((((dy x).sub (df x)).pow 2).const_mul 4) using 1
    norm_num
    field_simp
    ring
  have h := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt)
    (fun x => (d x).deriv) t 0
  have a : E 0 = 0 := by simp [E,w,z,f,g]
  rw [a] at h
  change y t = f t
  unfold E at h
  nlinarith [mul_nonneg p.le (sq_nonneg (v t-g t))]

def weighted (n x : ℝ) := 1+cos x+(1-cos x)/n

theorem linear {n r : ℝ} (hn : 1 < (n:ℝ)) (p : 0 < r) (e : r^2*(n-1:ℝ) = n)
    (a : ℝ → ℝ) (z : a 0 = 0) (d : ∀ t, HasDerivAt a (r*weighted n (a t)) t)
    (pos : ∀ t, 0 < weighted n (a t)) (t : ℝ) :
    weighted n (a t) = limit ((n:ℝ)-1) t := by
  have np : 0 < (n:ℝ) := by linarith
  have mp : 0 < (n:ℝ)-1 := by linarith
  let c := fun x => weighted n (a x)
  have cp (x) : 0 < c x := pos x
  have dc (x) : HasDerivAt c (-sin (a x)*c x/r) x := by
    have h := (d x).cos
    convert (h.const_add 1).add ((h.const_sub 1).div_const (n:ℝ)) using 1
    · rfl
    unfold c
    field_simp
    linarith only [congrArg (fun u => u*sin (a x)*weighted n (a x)) e]
  let y := fun x => 2/c x-1
  let v := fun x => 2*sin (a x)/(r*c x)
  have dy (x) : HasDerivAt y (v x) x := by
    have h := cp x
    convert ((hasDerivAt_const x (2:ℝ)).div (dc x) h.ne').sub_const 1 using 1
    unfold v
    field_simp
    ring
  have dv (x) : HasDerivAt v (2-4*y x/((n:ℝ)-1)) x := by
    have h := cp x
    have u : 2-4*y x/((n:ℝ)-1) = 2*cos (a x)+2*sin (a x)^2/(r^2*c x) := by
      have k : 1/r^2 = ((n:ℝ)-1)/n := by
        rw [div_eq_div_iff (by positivity) np.ne']
        linarith
      rw [show 2*sin (a x)^2/(r^2*c x) = 2*sin (a x)^2*(1/r^2)/c x by ring,k]
      unfold y
      field_simp
      have j : c x*n = (1+cos (a x))*n+(1-cos (a x)) := by
        unfold c weighted
        field_simp
      linear_combination (norm := ring_nf)
        2*((n:ℝ)-1)*(1-cos (a x))*j + 4*j - 2*((n:ℝ)-1)^2*(sin_sq_add_cos_sq (a x))
    rw [u]
    convert ((d x).sin.const_mul 2).div ((dc x).const_mul r) (by positivity) using 1
    change _ = (2*(cos (a x)*(r*c x))*(r*c x)-2*sin (a x)*(r*(-sin (a x)*c x/r)))/(r*c x)^2
    field_simp
    ring
  have sol := oscillator mp y v (by norm_num [y,c,weighted,z]) (by simp [v,z]) dy dv t
  unfold y at sol
  change c t = 2/(1+((n:ℝ)-1)*sin (t/√((n:ℝ)-1))^2)
  rw [eq_div_iff (by positivity)]
  have h := cp t
  field_simp at sol
  linarith

theorem attain (i : Fin n) (hn : 2 ≤ (n:ℝ)) :
    ∃ s : Flow n, C (s.a 0) = 2 ∧ P (s.v 0) = n*C (s.a 0)^2 ∧
      ∀ t, s.a t i = 0 ∧ C (s.a t) = limit ((n:ℝ)-1) t := by
  obtain ⟨s,a,r,st,init,p,e,z,d,h⟩ := trajectory i hn
  exact ⟨s,st,init,fun t => ⟨(h t).1,(h t).2.1.trans
    (linear (by linarith : 1 < (n:ℝ)) p e a z d (fun x => (h x).2.2) t)⟩⟩


private theorem grow {f d : ℝ → ℝ} (D : ∀ x, HasDerivAt f (d x) x)
    {a b : ℝ} (h : a ≤ b) (pos : ∀ x ∈ Set.Ioo a b, 0 ≤ d x) : f a ≤ f b := by
  rcases h.eq_or_lt with rfl|lt
  · exact le_rfl
  have c : Continuous f := continuous_iff_continuousAt.mpr fun x => (D x).continuousAt
  obtain ⟨x,hx,q⟩ := exists_hasDerivAt_eq_slope f d lt c.continuousOn (fun t _ => D t)
  have e := pos x hx
  rw [q,le_div_iff₀ (sub_pos.mpr lt)] at e
  linarith

private theorem cubic (x : ℝ) (p : 0 ≤ x) (u : x ≤ π/2) :
    x^3*cos x ≤ sin x^3 := by
  have low (y : ℝ) (a : 0 ≤ y) : y-y^3/6 ≤ sin y := by
    have h := grow (fun t => (hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub
      (((hasDerivAt_id' t).pow 3).div_const 6))) a (by
        intro t _
        norm_num
        linarith [Real.one_sub_sq_div_two_le_cos (x := t)])
    norm_num at h
    linarith
  have w := grow (fun t => ((((hasDerivAt_id' t).pow 2).div_const 2).const_sub 1 |>.add
    (((hasDerivAt_id' t).pow 4).div_const 24)).sub (hasDerivAt_cos t)) p (by
      intro t ht
      norm_num
      linarith [low t ht.1.le])
  norm_num at w
  have r : x^2 ≤ 4 := by nlinarith [pi_lt_four]
  have z : 0 ≤ x-x^3/6 := by nlinarith [mul_le_mul_of_nonneg_left r p]
  linarith only [pow_le_pow_left₀ z (low x p) 3,
    mul_nonneg (pow_nonneg p 3) (sub_nonneg.mpr w),
    mul_nonneg (pow_nonneg p 7) (show 0 ≤ 9-x^2 by linarith)]

def delta (m x : ℝ) := 2/(1+m*sin x^2)-2/(1+m*x^2)

theorem increasing {m a b : ℝ} (p : 0 < m) (l : 0 ≤ a) (h : a ≤ b)
    (u : b ≤ π/2) : delta m a ≤ delta m b := by
  have d (t : ℝ) := ((hasDerivAt_const t (2:ℝ)).div
    ((((hasDerivAt_sin t).pow 2).const_mul m).const_add 1)
    (show 1+m*sin t^2 ≠ 0 by positivity)).sub ((hasDerivAt_const t (2:ℝ)).div
    ((((hasDerivAt_id' t).pow 2).const_mul m).const_add 1)
    (show 1+m*t^2 ≠ 0 by positivity))
  apply grow d h
  intro x hx
  have xp := l.trans hx.1.le
  have xu := hx.2.le.trans u
  have s := sin_nonneg_of_nonneg_of_le_pi xp (show x ≤ π by linarith [pi_pos])
  have v := grow (fun t => (hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t)))
    xp (by
      intro t ht
      have r := sin_nonneg_of_nonneg_of_le_pi ht.1.le (show t ≤ π by linarith [ht.2,pi_pos])
      norm_num
      nlinarith [ht.1])
  simp at v
  have a1 : 0 ≤ x-sin x*cos x := by nlinarith [sin_le xp,cos_le_one x]
  have a2 := mul_nonneg (show 0 ≤ 2*m*x*sin x by positivity)
    (show 0 ≤ sin x-x*cos x by linarith)
  have a3 := mul_nonneg (show 0 ≤ m^2*x*sin x by positivity) (sub_nonneg.mpr (cubic x xp xu))
  norm_num
  field_simp
  linarith only [a1,a2,a3]

theorem detection (i : Fin n) (hn : 2 ≤ (n:ℝ)) {T e : ℝ} (pt : 0 < T)
    (turn : T/√((n:ℝ)-1) ≤ π/2) :
    (∃ s : Flow n, TraceAmbiguity.fits s T e ∧
      ∀ t ∈ Set.Icc (0:ℝ) T, cos (s.a t i) = 1) ↔
      limit ((n:ℝ)-1) T - TwinWindow.speed T ≤ e := by
  have p : 0 < (n:ℝ)-1 := by linarith
  constructor
  · rintro ⟨s,report,fixed⟩
    exact necessary s i p pt turn report fixed
  intro h
  obtain ⟨s,z,init,g⟩ := attain i hn
  refine ⟨s,⟨z,init,?_⟩,fun t _ => by rw [(g t).1,cos_zero]⟩
  intro t ht
  have low : TwinWindow.speed t ≤ C (s.a t) :=
    PopulationWindow.population ((Nat.zero_le i.val).trans_lt i.isLt) s init z t ht.1
  rw [abs_of_nonneg (sub_nonneg.mpr low),(g t).2]
  have eq (x : ℝ) : limit ((n:ℝ)-1) x - TwinWindow.speed x =
      delta ((n:ℝ)-1) (x/√((n:ℝ)-1)) := by
    unfold limit TwinWindow.speed delta
    rw [div_pow,sq_sqrt p.le,mul_div_cancel₀ _ p.ne']
  rw [eq] at h ⊢
  exact (increasing p (div_nonneg ht.1 (sqrt_nonneg _))
    (div_le_div_of_nonneg_right ht.2 (sqrt_nonneg _)) turn).trans h

/-- A shared report may deviate from each trajectory by e. -/
theorem midpoint (i : Fin n) (hn : 2 ≤ (n:ℝ)) {T e : ℝ} (pt : 0 < T)
    (turn : T/√((n:ℝ)-1) ≤ π/2) :
    (∃ (s : Flow n) (y : ℝ → ℝ), C (s.a 0) = 2 ∧ P (s.v 0) = n*C (s.a 0)^2 ∧
      ∀ t ∈ Set.Icc (0:ℝ) T, cos (s.a t i) = 1 ∧ |C (s.a t)-y t| ≤ e ∧
        |TwinWindow.speed t-y t| ≤ e) ↔
      limit ((n:ℝ)-1) T - TwinWindow.speed T ≤ 2*e := by
  rw [← detection i hn pt turn]
  constructor
  · rintro ⟨s,y,z,init,h⟩
    refine ⟨s,⟨z,init,?_⟩,fun t ht => (h t ht).1⟩
    intro t ht
    obtain ⟨_,a,b⟩ := h t ht
    obtain ⟨l,u⟩ := abs_le.mp a
    obtain ⟨r,v⟩ := abs_le.mp b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rintro ⟨s,⟨z,init,h⟩,fixed⟩
    refine ⟨s,fun t => (C (s.a t)+TwinWindow.speed t)/2,z,init,?_⟩
    intro t ht
    obtain ⟨l,u⟩ := abs_le.mp (h t ht)
    exact ⟨fixed t ht,abs_le.mpr ⟨by linarith,by linarith⟩,
      abs_le.mpr ⟨by linarith,by linarith⟩⟩

end
end DeepThought.FrozenOrbit
