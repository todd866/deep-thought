import PhaseWindow
namespace DeepThought.PhaseFrontier
open DeepThought.PhaseMargin DeepThought.PhaseWindow
noncomputable section

theorem quarter (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (reach : ∀ t ∈ Set.Icc 0 c,
      ∃ v h : ℝ, 0 ≤ v ∧ 0 ≤ h ∧ v^2 + h^2 = 1 ∧ a*v ≤ c-t ∧ b*h ≤ t) :
    a^2 + b^2 ≤ c^2 := by
  let d := a^2+b^2
  have hd : 0 < d := by unfold d; positivity
  let t := c*b^2/d
  have ht : t ≤ c := (div_le_iff₀ hd).mpr (by unfold d; nlinarith [mul_nonneg hc (sq_nonneg a)])
  obtain ⟨v,h,hv,hh,e,p,q⟩ := reach t ⟨by unfold t; positivity,ht⟩
  have r : v*d ≤ c*a := by
    apply le_of_mul_le_mul_left _ ha
    have u := mul_le_mul_of_nonneg_right p hd.le
    rw [sub_mul,show t*d = c*b^2 from div_mul_cancel₀ _ hd.ne'] at u
    unfold d at *
    linarith
  have s : h*d ≤ c*b := by
    apply le_of_mul_le_mul_left _ hb
    have u := mul_le_mul_of_nonneg_right q hd.le
    rw [show t*d = c*b^2 from div_mul_cancel₀ _ hd.ne'] at u
    linarith
  have f := pow_le_pow_left₀ (mul_nonneg hv hd.le) r 2
  have g := pow_le_pow_left₀ (mul_nonneg hh hd.le) s 2
  apply le_of_mul_le_mul_right _ hd
  change d*d ≤ c^2*d
  calc
    _ = (v*d)^2 + (h*d)^2 := by linear_combination -d^2*e
    _ ≤ (c*a)^2 + (c*b)^2 := add_le_add f g
    _ = _ := by unfold d; ring

theorem necessary (V : C(Domain,ℂ)) (H : Domain → ℝ)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (start : ∀ z, V (0,z) = 1) (finish : ∀ z, V (1,z) = (z:ℂ))
    (energy : ∀ p, ‖V p‖^2 + H p ^ 2 = 1)
    (visible : ∀ z (s t : unitInterval), a*‖V (s,z)-V (t,z)‖ ≤ 2*|(s:ℝ)-t|)
    (hidden : ∀ z (s t : unitInterval), b*|H (s,z)-H (t,z)| ≤ 2*|(s:ℝ)-t|) :
    a^2+b^2 ≤ 1 := by
  have sp : Speed V (2/a) := by
    intro z s t
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
    exact visible z s t
  obtain ⟨_,z,c,e,_⟩ := window V (2/a) 0 start (by simp [finish]) (by norm_num) sp
  have easy (u : unitInterval) (hu : ‖V (u,z)‖ = 1) :
      a^2+b^2 ≤ (2*|(c:ℝ)-u|)^2 := by
    have h0 : H (u,z) = 0 := by
      have g := energy (u,z)
      rw [hu] at g
      nlinarith
    apply quarter a b _ ha hb (by positivity)
    intro t ht
    obtain ⟨w,hw,hw'⟩ : ∃ w : unitInterval, 2*|(w:ℝ)-u| = t ∧
        2*|(w:ℝ)-c| = 2*|(c:ℝ)-u|-t := by
      rcases le_total (u:ℝ) c with k|k
      · rw [abs_of_nonneg (sub_nonneg.mpr k)] at ht ⊢
        refine ⟨⟨u+t/2,by constructor <;> linarith [ht.1,ht.2,u.property.1,c.property.2]⟩,?_⟩
        dsimp
        rw [abs_of_nonneg (by linarith [ht.1] : (u:ℝ)+t/2-u ≥ 0),
          abs_of_nonpos (by linarith [ht.2] : (u:ℝ)+t/2-c ≤ 0)]
        constructor <;> ring
      · rw [abs_of_nonpos (sub_nonpos.mpr k)] at ht ⊢
        refine ⟨⟨u-t/2,by constructor <;> linarith [ht.1,ht.2,u.property.2,c.property.1]⟩,?_⟩
        dsimp
        rw [abs_of_nonpos (by linarith [ht.1] : (u:ℝ)-t/2-u ≤ 0),
          abs_of_nonneg (by linarith [ht.2] : (u:ℝ)-t/2-c ≥ 0)]
        constructor <;> ring
    refine ⟨‖V (w,z)‖,|H (w,z)|,norm_nonneg _,abs_nonneg _,by rw [sq_abs,energy],?_,?_⟩
    · simpa only [e,sub_zero,hw'] using visible z w c
    · simpa only [h0,sub_zero,hw] using hidden z w u
  rcases le_total (c:ℝ) (1/2) with k|k
  · have q := easy 0 (by simp [start])
    change a^2+b^2 ≤ (2*|(c:ℝ)-0|)^2 at q
    rw [sub_zero,abs_of_nonneg c.property.1] at q
    nlinarith [c.property.1]
  · have q := easy 1 (by simp [finish])
    change a^2+b^2 ≤ (2*|(c:ℝ)-1|)^2 at q
    rw [abs_of_nonpos (sub_nonpos.mpr c.property.2)] at q
    nlinarith [c.property.2]

def Arc (a b t v h : ℝ) : Prop :=
  0 ≤ v ∧ 0 ≤ h ∧ v^2 + h^2 = 1 ∧
    ((b*h = t ∧ h ≤ b ∧ a ≤ v) ∨ (a*v = 1-t ∧ v ≤ a ∧ b ≤ h))

theorem arcExists {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (unit : a^2+b^2 = 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ∃ v h, Arc a b t v h := by
  rcases le_total t (b^2) with k|k
  · let h := t/b
    have u : 0 ≤ h := div_nonneg ht.1 hb.le
    have l : h ≤ b := (div_le_iff₀ hb).mpr (by nlinarith)
    have q : a^2 ≤ 1-h^2 := by nlinarith
    have g := Real.sq_sqrt ((sq_nonneg a).trans q)
    have p := Real.sqrt_nonneg (1-h^2)
    exact ⟨_,h,p,u,by linarith,.inl ⟨mul_div_cancel₀ _ hb.ne',l,by nlinarith⟩⟩
  · let v := (1-t)/a
    have u : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht.2) ha.le
    have l : v ≤ a := (div_le_iff₀ ha).mpr (by nlinarith)
    have q : b^2 ≤ 1-v^2 := by nlinarith
    have g := Real.sq_sqrt ((sq_nonneg b).trans q)
    have p := Real.sqrt_nonneg (1-v^2)
    exact ⟨v,_,u,p,by linarith,.inr ⟨mul_div_cancel₀ _ ha.ne',l,by nlinarith⟩⟩

theorem side {a b x y u v : ℝ} (ha : 0 < a)
    (ax : a ≤ x) (ay : a ≤ y) (ub : u ≤ b) (vb : v ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (e : x^2+u^2 = y^2+v^2) :
    a*|x-y| ≤ b*|u-v| := by
  have id : |x-y| *(x+y) = |u-v| *(u+v) := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ x+y),← abs_of_nonneg (by linarith : 0 ≤ u+v),
      ← abs_mul,← abs_mul,show (x-y)*(x+y) = -((u-v)*(u+v)) by nlinarith,abs_neg]
  nlinarith [mul_le_mul_of_nonneg_left (show 2*a ≤ x+y by linarith) (abs_nonneg (x-y)),
    mul_le_mul_of_nonneg_left (show u+v ≤ 2*b by linarith) (abs_nonneg (u-v))]

theorem arcSpeed {a b s t x y u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (unit : a^2+b^2 = 1) (p : Arc a b s x u) (q : Arc a b t y v) :
    a*|x-y| ≤ |s-t| ∧ b*|u-v| ≤ |s-t| := by
  obtain ⟨hx,hu,e,l⟩ := p
  obtain ⟨hy,hv,f,r⟩ := q
  have cross : ∀ X U Y V : ℝ, 0 ≤ X → 0 ≤ U → 0 ≤ Y → 0 ≤ V →
      X^2+U^2=1 → Y^2+V^2=1 → U ≤ b → a ≤ X → Y ≤ a → b ≤ V →
      a*|X-Y| ≤ |b*U-(1-a*Y)| ∧ b*|U-V| ≤ |b*U-(1-a*Y)| := by
    intro X U Y V X0 U0 Y0 V0 E F h i j k
    have m := side ha i (le_refl a) h (le_refl b) U0 hb.le (E.trans unit.symm)
    have n := side hb k (le_refl b) j (le_refl a) Y0 ha.le (by linarith : V^2+Y^2=b^2+a^2)
    rw [abs_of_nonneg (sub_nonneg.mpr i),abs_of_nonpos (sub_nonpos.mpr h)] at m
    rw [abs_of_nonneg (sub_nonneg.mpr k),abs_of_nonpos (sub_nonpos.mpr j)] at n
    rw [abs_of_nonneg (sub_nonneg.mpr (j.trans i)),abs_of_nonpos (sub_nonpos.mpr (h.trans k))]
    constructor <;> nlinarith [neg_le_abs (b*U-(1-a*Y))]
  rcases l with ⟨l,i,j⟩|⟨l,i,j⟩ <;> rcases r with ⟨r,k,m⟩|⟨r,k,m⟩
  · rw [← l,← r,← mul_sub,abs_mul,abs_of_pos hb]
    exact ⟨side ha j m i k hu hv (e.trans f.symm),le_rfl⟩
  · rw [← l,show t = 1-a*y by linarith]
    exact cross x u y v hx hu hy hv e f i j k m
  · rw [abs_sub_comm x,abs_sub_comm u,abs_sub_comm s,← r,show s = 1-a*x by linarith]
    exact cross y v x u hy hv hx hu f e k m i j
  · rw [show s-t = a*(y-x) by linarith,abs_mul,abs_of_pos ha,abs_sub_comm y]
    exact ⟨le_rfl,side hb j m i k hx hy (by linarith)⟩

def Trace (a b t : ℝ) (z x : ℂ) (h : ℝ) : Prop :=
  ∃ v, (x = (v:ℝ) ∧ Arc a b (2*t) v h) ∨ (x = z*v ∧ Arc a b (2-2*t) v h)

theorem traceExists {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (unit : a^2+b^2 = 1)
    (p : Domain) : ∃ x h, Trace a b p.1 p.2 x h := by
  rcases le_total (2*(p.1:ℝ)) 1 with k|k
  · obtain ⟨v,h,e⟩ := arcExists ha hb unit (2*p.1) ⟨by linarith [p.1.property.1],k⟩
    exact ⟨_,h,v,.inl ⟨rfl,e⟩⟩
  · obtain ⟨v,h,e⟩ := arcExists ha hb unit (2-2*p.1) ⟨by linarith [p.1.property.2],by linarith⟩
    exact ⟨_,h,v,.inr ⟨rfl,e⟩⟩

theorem traceSpeed {a b s t u v : ℝ} {x y : ℂ} (z : Circle)
    (ha : 0 < a) (hb : 0 < b) (unit : a^2+b^2 = 1)
    (p : Trace a b s z x u) (q : Trace a b t z y v) :
    a*‖x-y‖ ≤ 2*|s-t| ∧ b*|u-v| ≤ 2*|s-t| := by
  have mid : Arc a b 1 0 1 := ⟨le_rfl,zero_le_one,by norm_num,
    .inr ⟨by ring,ha.le,by nlinarith⟩⟩
  have cross : ∀ S T X Y U V : ℝ, Arc a b (2*S) X U → Arc a b (2-2*T) Y V →
      a*‖(X:ℂ)-z*Y‖ ≤ 2*|S-T| ∧ b*|U-V| ≤ 2*|S-T| := by
    intro S T X Y U V i j
    have k := arcSpeed ha hb unit i mid
    have l := arcSpeed ha hb unit j mid
    have endLe : ∀ r w h, Arc a b r w h → r ≤ 1 := by
      rintro r w h ⟨w0,_,_,⟨e,m,_⟩|⟨e,_,_⟩⟩ <;> nlinarith
    rw [sub_zero,abs_of_nonneg i.1,abs_of_nonpos (sub_nonpos.mpr (endLe _ _ _ i))] at k
    rw [sub_zero,abs_of_nonneg j.1,abs_of_nonpos (sub_nonpos.mpr (endLe _ _ _ j))] at l
    have n := norm_sub_le (X:ℂ) ((z:ℂ)*Y)
    rw [norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg i.1,abs_of_nonneg j.1] at n
    have h := abs_sub_le U 1 V
    rw [abs_sub_comm 1 V] at h
    constructor
    · linarith [mul_le_mul_of_nonneg_left n ha.le,neg_le_abs (S-T)]
    · linarith [mul_le_mul_of_nonneg_left h hb.le,neg_le_abs (S-T)]
  obtain ⟨X,⟨rfl,i⟩|⟨rfl,i⟩⟩ := p <;> obtain ⟨Y,⟨rfl,j⟩|⟨rfl,j⟩⟩ := q
  · have k := arcSpeed ha hb unit i j
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at k
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact k
  · exact cross s t X Y u v i j
  · rw [norm_sub_rev,abs_sub_comm u,abs_sub_comm s]
    exact cross t s Y X v u j i
  · have k := arcSpeed ha hb unit i j
    rw [show 2-2*s-(2-2*t) = 2*(t-s) by ring,abs_mul,abs_sub_comm t,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at k
    rw [← mul_sub,norm_mul,Circle.norm_coe,one_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact k

theorem sufficesOnBoundary {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (unit : a^2+b^2 = 1) :
    ∃ (V : C(Domain,ℂ)) (H : C(Domain,ℝ)),
      (∀ z, V (0,z) = 1) ∧ (∀ z, V (1,z) = (z:ℂ)) ∧
      (∀ p, ‖V p‖^2 + H p ^ 2 = 1) ∧
      ∀ z (s t : unitInterval), a*‖V (s,z)-V (t,z)‖ ≤ 2*|(s:ℝ)-t| ∧
        b*|H (s,z)-H (t,z)| ≤ 2*|(s:ℝ)-t| := by
  choose V H tr using traceExists ha hb unit
  have control (p q : Domain) :
      a*dist (V p) (V q) ≤ (2+a)*dist p q ∧ b*dist (H p) (H q) ≤ 2*dist p q := by
    have e : ∃ y, Trace a b q.1 p.2 y (H q) ∧ ‖y-V q‖ ≤ dist p.2 q.2 := by
      obtain ⟨v,⟨l,i⟩|⟨l,i⟩⟩ := tr q
      · exact ⟨V q,⟨v,.inl ⟨l,i⟩⟩,by rw [sub_self,norm_zero]; exact dist_nonneg⟩
      · refine ⟨_,⟨v,.inr ⟨rfl,i⟩⟩,?_⟩
        rw [l,← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg i.1]
        have m : v ≤ 1 := by nlinarith [i.2.2.1,sq_nonneg (H q)]
        exact (mul_le_of_le_one_right (norm_nonneg _) m).trans_eq (dist_eq_norm (p.2:ℂ) (q.2:ℂ)).symm
    obtain ⟨y,h,d⟩ := e
    have k := traceSpeed p.2 ha hb unit (tr p) h
    have f : |(p.1:ℝ)-q.1| ≤ dist p q := by
      rw [← Real.dist_eq]; exact le_max_left (dist p.1 q.1) (dist p.2 q.2)
    have g : dist p.2 q.2 ≤ dist p q := le_max_right _ _
    rw [dist_eq_norm,Real.dist_eq]
    constructor
    · have tri := dist_triangle (V p) y (V q)
      simp only [dist_eq_norm] at tri
      linarith [mul_le_mul_of_nonneg_left tri ha.le,
        mul_le_mul_of_nonneg_left (d.trans g) ha.le]
    · linarith
  have cv : Continuous V := by
    apply LipschitzWith.continuous (K := ⟨(2+a)/a,by positivity⟩)
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change _ ≤ (2+a)/a * _
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
    exact (control p q).1
  have ch : Continuous H := by
    apply LipschitzWith.continuous (K := ⟨2/b,by positivity⟩)
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change _ ≤ 2/b * _
    rw [div_mul_eq_mul_div,le_div_iff₀ hb,mul_comm]
    exact (control p q).2
  refine ⟨⟨V,cv⟩,⟨H,ch⟩,?_,?_,?_,fun z s t => traceSpeed z ha hb unit (tr (s,z)) (tr (t,z))⟩
  · intro z
    have t : Trace a b 0 z 1 0 := ⟨1,.inl ⟨by simp,by
      exact ⟨zero_le_one,le_rfl,by norm_num,.inl ⟨by ring,hb.le,by nlinarith⟩⟩⟩⟩
    have k := (traceSpeed z ha hb unit (tr (0,z)) t).1
    change V (0,z) = 1
    change a*‖V (0,z)-1‖ ≤ 2*|(0:ℝ)-0| at k
    norm_num at k
    by_contra e
    linarith [mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr e))]
  · intro z
    have t : Trace a b 1 z z 0 := ⟨1,.inr ⟨by simp,by
      exact ⟨zero_le_one,le_rfl,by norm_num,.inl ⟨by ring,hb.le,by nlinarith⟩⟩⟩⟩
    have k := (traceSpeed z ha hb unit (tr (1,z)) t).1
    change V (1,z) = (z:ℂ)
    change a*‖V (1,z)-z‖ ≤ 2*|(1:ℝ)-1| at k
    norm_num at k
    by_contra e
    linarith [mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr e))]
  · intro p
    change ‖V p‖^2 + H p ^ 2 = 1
    obtain ⟨v,⟨l,i⟩|⟨l,i⟩⟩ := tr p
    · rw [l,Complex.norm_real,Real.norm_eq_abs,sq_abs,i.2.2.1]
    · rw [l,norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,i.2.2.1]
end
end DeepThought.PhaseFrontier
