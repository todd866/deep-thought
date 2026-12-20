import SmoothFold

namespace DeepThought.AnalyticFold
open Real
noncomputable section

def bend (k x : ℝ) := x^2 * ((exp (2*k*x)-1)/(exp (2*k*x)+1))
def orbit (k t : ℝ) := (cos t, bend k (sin t))
def track (t : ℝ) := (cos t, (sin t)^2)

lemma analyticBend (k x : ℝ) : AnalyticAt ℝ (bend k) x := by
  have h : AnalyticAt ℝ (fun y => exp (2*k*y)) x :=
    ((analyticAt_const (v := 2*k)).mul analyticAt_id).rexp
  have a : AnalyticAt ℝ (fun _ : ℝ => (1:ℝ)) x := analyticAt_const
  exact (analyticAt_id.pow 2).mul ((h.sub a).div (h.add a)
    (by change exp (2*k*x)+1 ≠ 0; positivity))

theorem analytic (k : ℝ) : AnalyticOnNhd ℝ (orbit k) Set.univ ∧
    AnalyticOnNhd ℝ track Set.univ := by
  constructor
  · intro t _
    exact Real.analyticAt_cos.prod ((analyticBend k (sin t)).comp Real.analyticAt_sin)
  · intro t _
    exact Real.analyticAt_cos.prod (Real.analyticAt_sin.pow 2)

lemma odd (k x : ℝ) : bend k (-x) = -bend k x := by
  unfold bend
  rw [mul_neg,exp_neg]
  field_simp
  ring

lemma positive (k x : ℝ) (hk : 0 < k) (hx : 0 < x) : 0 < bend k x := by
  have h := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2*k*x))
  unfold bend
  positivity

lemma closePos (k x : ℝ) (hk : 0 < k) (hx : 0 ≤ x) :
    0 ≤ x^2 - |bend k x| ∧ x^2 - |bend k x| ≤ 2/k^2 := by
  have hn : 0 ≤ bend k x := by
    rcases hx.eq_or_lt with e|l
    · subst x; simp [bend]
    exact (positive k x hk l).le
  rw [abs_of_nonneg hn]
  have e : x^2 - bend k x = 2*x^2/(exp (2*k*x)+1) := by
    unfold bend
    field_simp
    ring
  rw [e]
  constructor
  · positivity
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [show 2*k*x = k*x+k*x by ring,exp_add]
  have g : k*x ≤ exp (k*x) := by linarith [add_one_le_exp (k*x)]
  have q := pow_le_pow_left₀ (mul_nonneg hk.le hx) g 2
  nlinarith

theorem uniform (k : ℝ) (hk : 0 < k) (t : ℝ) :
    dist (SmoothFold.read (orbit k t)) (SmoothFold.read (track t)) ≤ 2/k^2 := by
  have h := closePos k |sin t| hk (abs_nonneg _)
  rw [sq_abs,show |bend k (|sin t|)| = |bend k (sin t)| by
    rcases le_total 0 (sin t) with e|e
    · rw [abs_of_nonneg e]
    · rw [abs_of_nonpos e,odd,abs_neg]] at h
  simp only [SmoothFold.read,orbit,track,Prod.dist_eq,dist_self,
    abs_of_nonneg (sq_nonneg (sin t)),Real.dist_eq]
  rw [abs_sub_comm,abs_of_nonneg h.1]
  exact max_le (by positivity) h.2

def emb (k : ℝ) (z : Circle) := ((z:ℂ).re, bend k (z:ℂ).im)
def graph (x : SmoothFold.Segment) := (x.val,1-x.val^2)

theorem circle (k : ℝ) (hk : 0 < k) : Nonempty (Circle ≃ₜ Set.range (orbit k)) := by
  have h : Continuous (bend k) := continuous_iff_continuousAt.mpr
    (fun x => (analyticBend k x).continuousAt)
  have hc : Continuous (emb k) := by unfold emb; fun_prop
  have hi : Function.Injective (emb k) := by
    intro z w he
    obtain ⟨a,b⟩ := Prod.mk.inj he
    apply Subtype.ext
    apply Complex.ext a
    have norm (p : Circle) : (p:ℂ).re^2 + (p:ℂ).im^2 = 1 := by
      have g := Complex.sq_norm (p:ℂ)
      rw [Circle.norm_coe,Complex.normSq_apply] at g
      nlinarith
    have sq : (z:ℂ).im^2 = (w:ℂ).im^2 := by
      have g := norm z
      rw [a] at g
      linarith [norm w]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
    · exact e
    · rw [e,odd] at b
      rcases lt_trichotomy (w:ℂ).im 0 with l|q|r
      · have g := positive k _ hk (neg_pos.mpr l)
        rw [odd] at g
        linarith
      · linarith
      · linarith [positive k _ hk r]
  have point (t : ℝ) : emb k (Circle.exp t) = orbit k t := by
    simp [emb,orbit,Circle.coe_exp,Complex.exp_re,Complex.exp_im]
  have e : Set.range (emb k) = Set.range (orbit k) := by
    ext p
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨t,rfl⟩ := Circle.exp_surjective z
      exact ⟨t,(point t).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨Circle.exp t,point t⟩
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr e)⟩

theorem segment : Nonempty (SmoothFold.Segment ≃ₜ Set.range track) := by
  have hc : Continuous graph := by unfold graph; fun_prop
  have hi : Function.Injective graph := fun _ _ e => Subtype.ext (congrArg Prod.fst e)
  have point (t : ℝ) : track t = (cos t,1-cos t^2) := by
    unfold track
    rw [show sin t^2 = 1-cos t^2 by linarith [sin_sq_add_cos_sq t]]
  have e : Set.range graph = Set.range track := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨arccos x.val,by rw [point,cos_arccos x.property.1 x.property.2]; rfl⟩
    · rintro ⟨t,rfl⟩
      exact ⟨⟨cos t,neg_one_le_cos t,cos_le_one t⟩,(point t).symm⟩
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr e)⟩

theorem distinct (k : ℝ) (hk : 0 < k) : IsEmpty (Set.range (orbit k) ≃ₜ Set.range track) := by
  obtain ⟨a⟩ := SmoothFold.loopTopology
  obtain ⟨b⟩ := SmoothFold.arcTopology
  obtain ⟨c⟩ := circle k hk
  obtain ⟨d⟩ := segment
  exact ⟨fun e => SmoothFold.different.false
    (a.symm.trans (c.trans (e.trans (d.symm.trans b))))⟩

theorem separated (k : ℝ) (hk : 2 ≤ k) (s : ℝ) :
    1/2 ≤ dist (orbit k (-(π/2))) (track s) := by
  have h : 1/2 ≤ bend k 1 := by
    unfold bend
    rw [one_pow,one_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith [add_one_le_exp (2*k*1)]
  simp only [orbit,track,Prod.dist_eq,Real.dist_eq,sin_neg,sin_pi_div_two,odd]
  exact le_max_of_le_right (le_trans (by nlinarith [sq_nonneg (sin s)]) (neg_le_abs _))

theorem finitePrecision (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℝ, 2 ≤ k ∧
      (∀ t, dist (SmoothFold.read (orbit k t)) (SmoothFold.read (track t)) < ε) ∧
      (∀ s, 1/2 ≤ dist (orbit k (-(π/2))) (track s)) ∧
      IsEmpty (Set.range (orbit k) ≃ₜ Set.range track) := by
  let k := 2 + 2/ε
  have hk : 2 ≤ k := le_add_of_nonneg_right (by positivity)
  have hp : 0 < k := by linarith
  refine ⟨k,hk,fun t => lt_of_le_of_lt (uniform k hp t) ?_,separated k hk,distinct k hp⟩
  apply (div_lt_iff₀ (by positivity : 0 < k^2)).mpr
  have e : 2 < k*ε := (div_lt_iff₀ he).mp (by unfold k; linarith)
  nlinarith [mul_le_mul_of_nonneg_left (show k ≤ k^2 by nlinarith) he.le]

lemma slope (k x : ℝ) :
    HasDerivAt (bend k) (2*x*((exp (2*k*x)-1)/(exp (2*k*x)+1)) +
      4*k*x^2*exp (2*k*x)/(exp (2*k*x)+1)^2) x := by
  have h := ((hasDerivAt_id' x).const_mul (2*k)).exp
  have e := (h.sub_const 1).div (h.add_const 1)
    (by change exp (2*k*x)+1 ≠ 0; positivity)
  convert ((hasDerivAt_id' x).pow 2).mul e using 1
  all_goals first | rfl | (simp only [Pi.pow_apply,Pi.div_apply,Nat.cast_ofNat]; ring)

lemma changeBound (z : ℝ) : |z| *exp z ≤ (exp z+1)^2 := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp z) (exp_pos z).le,exp_pos z]
  · rw [abs_of_nonpos h]
    have u := mul_le_mul_of_nonneg_right (add_one_le_exp (-z)) (exp_pos z).le
    rw [← exp_add,neg_add_cancel,exp_zero] at u
    nlinarith [exp_pos z,sq_nonneg (exp z)]

theorem speed (k t : ℝ) (hk : 0 < k) : ‖deriv (orbit k) t‖ ≤ 4 := by
  let x := sin t
  let E := exp (2*k*x)
  have hx : |x| ≤ 1 := abs_sin_le_one t
  have hp : 0 < E := exp_pos _
  have h1 : |(E-1)/(E+1)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by linarith : 0 < E+1),div_le_iff₀ (by linarith : 0 < E+1),abs_le]
    constructor <;> linarith
  have h2 : |4*k*x^2*E/(E+1)^2| ≤ 2 := by
    have e := changeBound (2*k*x)
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*k)] at e
    change 2*k*|x| *E ≤ (E+1)^2 at e
    have q : x^2 ≤ |x| := by nlinarith [sq_abs x,abs_nonneg x]
    rw [abs_of_nonneg (by positivity : 0 ≤ 4*k*x^2*E/(E+1)^2),
      div_le_iff₀ (by positivity : 0 < (E+1)^2)]
    linarith [mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ 4*k*E)]
  have h3 : |2*x*((E-1)/(E+1))| ≤ 2 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_of_le_one_right (by positivity) h1).trans (by linarith)
  have h := (Real.hasDerivAt_cos t).prodMk ((slope k (sin t)).comp t (Real.hasDerivAt_sin t))
  simp only [Function.comp_apply] at h
  unfold orbit
  rw [h.deriv,Prod.norm_def]
  apply max_le
  · simpa only [Real.norm_eq_abs,abs_neg] using (abs_sin_le_one t).trans (by norm_num : (1:ℝ) ≤ 4)
  · change ‖(2*x*((E-1)/(E+1))+4*k*x^2*E/(E+1)^2)*cos t‖ ≤ 4
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one t)).trans ?_
    exact (abs_add_le _ _).trans (by linarith)

end
end DeepThought.AnalyticFold
