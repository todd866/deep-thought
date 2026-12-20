import Mathlib

namespace DeepThought.PhaseObstruction
open Real
open scoped ComplexConjugate
noncomputable section

abbrev Pair := ℂ × ℂ
def energy (x : Pair) := ‖x.1‖^2 + ‖x.2‖^2
abbrev UnitPair := {x : Pair // energy x = 1}

def cap (p : unitInterval × Circle) : UnitPair :=
  ⟨((Real.sqrt p.1.val : ℂ) * (p.2 : ℂ), (Real.sqrt (1-p.1.val) : ℂ)),by
    simp only [energy,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sq_sqrt p.1.property.1,Real.sq_sqrt (sub_nonneg.mpr p.1.property.2)]
    ring⟩

lemma capContinuous : Continuous cap := by
  unfold cap
  fun_prop

lemma antipode (f : Circle → ℝ) (hf : Continuous f) : ∃ z, f z = f (-z) := by
  let g := fun t : ℝ => f (Circle.exp t) - f (-(Circle.exp t))
  have hg : Continuous g := by unfold g; fun_prop
  have ep : Circle.exp π = -1 := by
    apply Subtype.ext
    simp [Circle.coe_exp,Complex.exp_pi_mul_I]
  have ends : g π = -g 0 := by simp [g,ep]
  have hex : ∃ t, g t = 0 := by
    rcases le_total (g 0) 0 with h|h
    · obtain ⟨t,_,e⟩ := intermediate_value_Icc Real.pi_pos.le hg.continuousOn
        (show (0:ℝ) ∈ Set.Icc (g 0) (g π) from ⟨h,by linarith⟩)
      exact ⟨t,e⟩
    · obtain ⟨t,_,e⟩ := intermediate_value_Icc' Real.pi_pos.le hg.continuousOn
        (show (0:ℝ) ∈ Set.Icc (g π) (g 0) from ⟨by linarith,h⟩)
      exact ⟨t,e⟩
  obtain ⟨t,h⟩ := hex
  exact ⟨Circle.exp t,sub_eq_zero.mp h⟩

theorem collision (f : UnitPair → Circle) (hf : Continuous f) :
    ∃ z : Circle, f (cap (1,z)) = f (cap (1,-z)) := by
  let H : C(unitInterval × Circle,Circle) := ⟨f ∘ cap,hf.comp capContinuous⟩
  obtain ⟨a,ha⟩ := Circle.exp_surjective (H (0,1))
  let base : C(Circle,ℝ) := ContinuousMap.const _ a
  have init : ∀ z, H (0,z) = Circle.exp (base z) := by
    intro z
    change f (cap (0,z)) = Circle.exp a
    rw [ha]
    change f (cap (0,z)) = f (cap (0,1))
    congr 1
    apply Subtype.ext
    simp [cap]
  let cov := Circle.isCoveringMap_exp
  let lift := cov.liftHomotopy H base init
  have e (z : Circle) : Circle.exp (lift (1,z)) = f (cap (1,z)) :=
    congrFun (cov.liftHomotopy_lifts H base init) (1,z)
  obtain ⟨z,h⟩ := antipode (fun z => lift (1,z)) (by fun_prop)
  exact ⟨z,(e z).symm.trans ((congrArg Circle.exp h).trans (e (-z)))⟩

def overlap (x y : Pair) := conj x.1*y.1 + conj x.2*y.2

theorem orthogonal (F : UnitPair → Pair) (hf : Continuous F)
    (even : ∀ x y : UnitPair, y.val = -x.val → F y = F x) :
    ∃ x, overlap x.val (F x) = 0 := by
  by_contra! h
  let g := fun x : UnitPair => overlap x.val (F x)
  have hg : Continuous g := by unfold g overlap; fun_prop
  have nz (x) : g x ≠ 0 := h x
  let f : UnitPair → Circle := fun x => ⟨g x / (‖g x‖ : ℂ),by
    change g x / (‖g x‖ : ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    simp [Complex.norm_real,norm_ne_zero_iff.mpr (nz x)]⟩
  have cf : Continuous f := by
    unfold f
    apply Continuous.subtype_mk
    apply Continuous.div hg (by fun_prop)
    intro x
    exact_mod_cast norm_ne_zero_iff.mpr (nz x)
  obtain ⟨z,e⟩ := collision f cf
  have m : (cap (1,-z)).val = -(cap (1,z)).val := by simp [cap]
  have n : g (cap (1,-z)) = -g (cap (1,z)) := by
    unfold g
    rw [even _ _ m,m]
    simp [overlap,neg_mul,add_comm]
  have t := congrArg (fun u : Circle => (u:ℂ)) e
  change g (cap (1,z)) / (‖g (cap (1,z))‖ : ℂ) =
    g (cap (1,-z)) / (‖g (cap (1,-z))‖ : ℂ) at t
  rw [n,norm_neg] at t
  have ht := (div_left_inj₀ (show (‖g (cap (1,z))‖ : ℂ) ≠ 0 by
    exact_mod_cast norm_ne_zero_iff.mpr (nz _))).mp t
  apply nz (cap (1,z))
  linear_combination ht / 2

def rotate (u : ℂ) (x : Pair) : Pair := (u*x.1,u*x.2)

lemma pythagoras (x y : Pair) (h : overlap x y = 0) (u : ℂ) (hu : ‖u‖ = 1) :
    energy (y-rotate u x) = energy y + energy x := by
  have e : overlap (rotate u x) y = 0 := by
    unfold overlap at *
    simp only [rotate,map_mul]
    rw [show conj u * conj x.1 * y.1 + conj u * conj x.2 * y.2 =
      conj u * (conj x.1*y.1 + conj x.2*y.2) by ring,h,mul_zero]
  have r := congrArg Complex.re e
  have eq : energy (rotate u x) = energy x := by simp [rotate,energy,hu]
  rw [← eq]
  generalize rotate u x = z at r ⊢
  simp only [overlap,Complex.add_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,
    Complex.zero_re] at r
  simp only [energy,Prod.fst_sub,Prod.snd_sub,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  linarith

theorem worstCase (F : UnitPair → Pair) (hf : Continuous F)
    (even : ∀ x y : UnitPair, y.val = -x.val → F y = F x) :
    ∃ x : UnitPair, ∀ u : ℂ, ‖u‖ = 1 →
      energy (F x - rotate u x.val) = energy (F x) + 1 := by
  obtain ⟨x,hx⟩ := orthogonal F hf even
  exact ⟨x,fun u hu => by rw [pythagoras _ _ hx u hu,x.property]⟩

def invariant (x : Pair) : ℝ × ℝ × ℂ :=
  (‖x.1‖,‖x.2‖,conj x.1*x.2)

theorem continuousReadout : Continuous invariant := by unfold invariant; fun_prop

theorem invariantRot (x : Pair) (u : ℂ) (hu : ‖u‖ = 1) :
    invariant (rotate u x) = invariant x := by
  have e : u * conj u = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
    norm_num
  simp only [invariant,rotate,norm_mul,hu,one_mul,map_mul]
  rw [show conj u * conj x.1 * (u*x.2) = u*conj u*(conj x.1*x.2) by ring,e,one_mul]

lemma align (a b : ℂ) (ha : a ≠ 0) (h : ‖a‖ = ‖b‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u*a = b := by
  exact ⟨b/a,by rw [norm_div,← h,div_self (norm_ne_zero_iff.mpr ha)],div_mul_cancel₀ _ ha⟩

theorem complete (x y : Pair) : invariant x = invariant y ↔
    ∃ u : ℂ, ‖u‖ = 1 ∧ rotate u x = y := by
  constructor
  · intro h
    obtain ⟨ha,hb,hd⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    by_cases z : x.1 = 0
    · have e : y.1 = 0 := norm_eq_zero.mp (ha.symm.trans (by simp [z]))
      by_cases p : x.2 = 0
      · have q : y.2 = 0 := norm_eq_zero.mp (hb.symm.trans (by simp [p]))
        exact ⟨1,norm_one,Prod.ext (by simp [rotate,z,e]) (by simp [rotate,p,q])⟩
      obtain ⟨u,hu,he⟩ := align _ _ p hb
      exact ⟨u,hu,Prod.ext (by simp [rotate,z,e]) he⟩
    obtain ⟨u,hu,he⟩ := align _ _ z ha
    have e : y.1 ≠ 0 := norm_ne_zero_iff.mp (ha ▸ norm_ne_zero_iff.mpr z)
    have t := congrArg (fun p => p.2.2) ((invariantRot x u hu).trans h)
    change conj (u*x.1)*(u*x.2) = conj y.1*y.2 at t
    rw [he] at t
    exact ⟨u,hu,Prod.ext he (mul_left_cancel₀ (by simpa using e : conj y.1 ≠ 0) t)⟩
  · rintro ⟨u,hu,rfl⟩
    exact (invariantRot x u hu).symm

abbrev Globe := {p : ℝ × ℂ // p.1^2 + ‖p.2‖^2 = 1}

def hopf (x : UnitPair) : Globe :=
  ⟨(‖x.val.1‖^2-‖x.val.2‖^2,2*(conj x.val.1*x.val.2)),by
    have h := x.property
    unfold energy at h
    simp only [norm_mul,Complex.norm_conj,Complex.norm_ofNat]
    nlinarith [congrArg (fun t : ℝ => t^2) h]⟩

theorem hopfContinuous : Continuous hopf := by unfold hopf; fun_prop

theorem onto : Function.Surjective hopf := by
  rintro ⟨⟨t,z⟩,h⟩
  change t^2+‖z‖^2=1 at h
  have ht : -1 ≤ t := by nlinarith [sq_nonneg ‖z‖]
  rcases ht.eq_or_lt with e|e
  · have hz : z = 0 := norm_eq_zero.mp (by nlinarith)
    subst t z
    refine ⟨⟨(0,1),by norm_num [energy]⟩,?_⟩
    apply Subtype.ext
    norm_num [hopf]
  let a := Real.sqrt ((1+t)/2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have a2 : a^2 = (1+t)/2 := Real.sq_sqrt (by linarith)
  let b := z/(2*(a:ℂ))
  have b2 : ‖b‖^2 = (1-t)/2 := by
    unfold b
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,
      Complex.norm_ofNat,div_pow]
    apply (div_eq_iff (by positivity : (2*a)^2 ≠ 0)).mpr
    rw [mul_pow,a2]
    nlinarith
  have na : ‖(a:ℂ)‖^2 = (1+t)/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,a2]
  have unit : energy ((a:ℂ),b) = 1 := by
    change ‖(a:ℂ)‖^2 + ‖b‖^2 = 1
    linarith
  refine ⟨⟨((a:ℂ),b),unit⟩,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · change ‖(a:ℂ)‖^2 - ‖b‖^2 = t
    linarith
  · change 2*(conj (a:ℂ)*b) = z
    rw [Complex.conj_ofReal,← mul_assoc]
    exact mul_div_cancel₀ _ (by exact_mod_cast (by positivity : (2:ℝ)*a ≠ 0))

theorem fibers (x y : UnitPair) : hopf x = hopf y ↔
    ∃ u : ℂ, ‖u‖ = 1 ∧ rotate u x.val = y.val := by
  rw [← complete]
  have a := x.property
  have b := y.property
  unfold energy at a b
  simp only [hopf,invariant,Subtype.mk.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨?_,?_,mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) k⟩
    · nlinarith [norm_nonneg x.val.1,norm_nonneg y.val.1]
    · nlinarith [norm_nonneg x.val.2,norm_nonneg y.val.2]
  · rintro ⟨h,k,g⟩
    rw [h,k,g]
    exact ⟨rfl,rfl⟩

theorem forcedError (decode : Globe → UnitPair) (h : Continuous decode) :
    ∃ x : UnitPair, ∀ u : ℂ, ‖u‖ = 1 →
      energy ((decode (hopf x)).val - rotate u x.val) = 2 := by
  have ev : ∀ x y : UnitPair, y.val = -x.val → (decode (hopf y)).val = (decode (hopf x)).val := by
    intro x y e
    have q : hopf x = hopf y :=
      (fibers x y).mpr ⟨-1,by simp,by rw [e]; exact Prod.ext (by simp [rotate]) (by simp [rotate])⟩
    rw [q]
  obtain ⟨x,hx⟩ := worstCase (fun x => (decode (hopf x)).val)
    (continuous_subtype_val.comp (h.comp hopfContinuous)) ev
  exact ⟨x,fun u hu => by simpa [(decode (hopf x)).property,one_add_one_eq_two] using hx u hu⟩

lemma globeIdentity (x y : UnitPair) :
    ((hopf x).val.1+(hopf y).val.1)^2 + ‖(hopf x).val.2+(hopf y).val.2‖^2 =
    4*‖overlap x.val y.val‖^2 := by
  have e : energy x.val = energy y.val := x.property.trans y.property.symm
  have q : (energy x.val-energy y.val)^2 = 0 := by rw [e]; ring
  simp only [energy,Complex.sq_norm,Complex.normSq_apply] at q
  simp only [hopf,overlap,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.re_ofNat,Complex.im_ofNat]
  linear_combination q

theorem antipodalRecord (decode : Globe → UnitPair) (h : Continuous decode) :
    ∃ p : Globe, (hopf (decode p)).val = -p.val := by
  have ev : ∀ x y : UnitPair, y.val = -x.val → (decode (hopf y)).val = (decode (hopf x)).val := by
    intro x y e
    have q : hopf x = hopf y := by
      apply Subtype.ext
      simp [hopf,e]
    rw [q]
  obtain ⟨x,hx⟩ := orthogonal (fun x => (decode (hopf x)).val)
    (continuous_subtype_val.comp (h.comp hopfContinuous)) ev
  have g := globeIdentity x (decode (hopf x))
  rw [hx,norm_zero] at g
  obtain ⟨a,b⟩ := add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _) |>.mp
    (show ((hopf x).val.1+(hopf (decode (hopf x))).val.1)^2 +
      ‖(hopf x).val.2+(hopf (decode (hopf x))).val.2‖^2 = 0 by linarith)
  refine ⟨hopf x,Prod.ext ?_ ?_⟩
  · rw [Prod.fst_neg]
    nlinarith
  · rw [Prod.snd_neg]
    have e := norm_eq_zero.mp (sq_eq_zero_iff.mp b)
    rw [add_comm] at e
    exact eq_neg_of_add_eq_zero_left e

end
end DeepThought.PhaseObstruction
