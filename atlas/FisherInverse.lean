import GlobalFisher
noncomputable section
namespace DeepThought.FisherInverse
open GlobalFisher

structure Shape where
  p : ℝ
  q : ℝ
  r : ℝ

def eligible (s : Shape) := valid s.p s.q s.r ∧ s.p+s.q < 1
def flips (s : Shape) := ∃ x y, curvature (family s.p s.q s.r) x y < 0
def response (s : Shape) (a b : ℝ) := s.p*a^2 + s.q*b^2 + 2*s.r*a*b

/-- One directional squared length, after subtracting the known paraboloid. -/
def residual (s : Shape) (x y u v : ℝ) :=
  let g := family s.p s.q s.r
  E g x y*u^2 + 2*F g x y*u*v + G g x y*v^2 -
    (u^2+v^2+(x*u+y*v)^2)

theorem factor (s : Shape) (x y u v : ℝ) :
    residual s x y u v = response s (x*u-y*v) (y*u+x*v) := by
  simp only [residual,E,F,G,family,response]
  ring

theorem blindOrigin (s : Shape) (u v : ℝ) : residual s 0 0 u v = 0 := by
  simp [factor,response]

def reconstruct (x y a b c : ℝ) : Shape :=
  let d := (x^2+y^2)^2
  ⟨a/d,b/d,(c-a-b)/(2*d)⟩

theorem recover (s : Shape) (x y : ℝ) (h : 0 < x^2+y^2) :
    reconstruct x y (residual s x y x (-y)) (residual s x y y x)
      (residual s x y (x+y) (x-y)) = s := by
  cases s
  simp only [reconstruct,factor,response]
  congr 1 <;> field_simp <;> ring

def iso : Shape := ⟨1/4,1/4,0⟩
def line (a b : ℝ) : Shape := ⟨a^2,b^2,a*b⟩

theorem isoFlips : eligible iso ∧ flips iso := by
  have h : eligible iso := by norm_num [eligible,iso,valid]
  exact ⟨h,(reversal h.1 h.2).mpr (by norm_num [iso])⟩

theorem lineSafe (a b : ℝ) (h : a^2+b^2 < 1) :
    eligible (line a b) ∧ ¬flips (line a b) := by
  have k : eligible (line a b) :=
    ⟨⟨sq_nonneg _,sq_nonneg _,by simp only [line];exact le_of_eq (by ring)⟩,h⟩
  refine ⟨k,fun e => ?_⟩
  have u := (reversal k.1 k.2).mp e
  simp only [line,mul_pow] at u
  exact lt_irrefl _ u

theorem lineRead (a b u v : ℝ) :
    response (line a b) u v = (a*u+b*v)^2 := by
  simp only [response,line]
  ring

/-- Use the bisector of the two unit queries in coefficient space. -/
theorem bisector (a b c d : ℝ) (u : a^2+b^2 = 1) (v : c^2+d^2 = 1)
    (acute : 0 ≤ a*c+b*d) :
    ∃ s, eligible s ∧ ¬flips s ∧ response s a b = response iso a b ∧
      response s c d = response iso c d := by
  let t := 2*(1+a*c+b*d)
  have pos : 0 < t := by unfold t; linarith
  have small : ((a+c)/t)^2+((b+d)/t)^2 < 1 := by
    rw [div_pow,div_pow,← add_div,div_lt_iff₀ (by positivity)]
    have z : (a+c)^2+(b+d)^2 = t := by unfold t; linarith
    have w : 2 ≤ t := by unfold t; linarith
    nlinarith
  have l : (a+c)/t*a+(b+d)/t*b = 1/2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff pos.ne']
    unfold t
    linarith
  have r : (a+c)/t*c+(b+d)/t*d = 1/2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff pos.ne']
    unfold t
    linarith
  have good := lineSafe _ _ small
  refine ⟨_,good.1,good.2,?_,?_⟩
  · rw [lineRead,l]; simp only [response,iso]; linarith
  · rw [lineRead,r]; simp only [response,iso]; linarith

theorem twoFail (a b c d : ℝ) (u : a^2+b^2 = 1) (v : c^2+d^2 = 1) :
    ∃ s, eligible s ∧ ¬flips s ∧ response s a b = response iso a b ∧
      response s c d = response iso c d := by
  by_cases h : 0 ≤ a*c+b*d
  · exact bisector a b c d u v h
  obtain ⟨s,k,f,l,r⟩ := bisector a b (-c) (-d) u (by nlinarith) (by linarith)
  refine ⟨s,k,f,l,?_⟩
  simp only [response] at r ⊢
  linarith

abbrev Query := {w : ℝ × ℝ // w.1^2+w.2^2 = 1}
def readout (s : Shape) (w : Query) := response s w.val.1 w.val.2

theorem adaptiveFail (first : Query) (next : ℝ → Query) :
    ∃ s, eligible s ∧ ¬flips s ∧
      readout s first = readout iso first ∧
      readout s (next (readout s first)) = readout iso (next (readout iso first)) := by
  let second := next (readout iso first)
  obtain ⟨s,g,k,l,r⟩ := twoFail _ _ _ _ first.property second.property
  have e : readout s first = readout iso first := l
  exact ⟨s,g,k,e,by rw [e]; exact r⟩

/-- Two diagonal shapes with the same trace and arbitrarily close responses. -/
def split (t : ℝ) : Shape := ⟨1/2-t,t,0⟩

theorem close (t : ℝ) (ht : 0 ≤ t) (w : Query) :
    |readout (split t) w - readout (split 0) w| ≤ t := by
  obtain ⟨⟨a,b⟩,h⟩ := w
  change a^2+b^2 = 1 at h
  simp only [readout,response,split]
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg ht (sq_nonneg a),mul_nonneg ht (sq_nonneg b),
    congrArg (fun z : ℝ => t*z) h]

theorem splitGood (t : ℝ) (lo : 0 ≤ t) (hi : t < 1/2) : eligible (split t) := by
  simp only [eligible,valid,split]
  exact ⟨⟨by linarith,lo,by nlinarith⟩,by linarith⟩

theorem finitePrecision (ε B : ℝ) (he : 0 < ε) (hb : 0 ≤ B) :
    ∃ s, eligible s ∧ flips s ∧ eligible (split 0) ∧ ¬flips (split 0) ∧
      s.p+s.q = (split 0).p+(split 0).q ∧
      (∀ w : Query, |readout s w - readout (split 0) w| < ε) ∧
      ∀ x y : ℝ, x^2+y^2 ≤ B → 0 ≤ curvature (family s.p s.q s.r) x y := by
  let t := min (ε/2) (1/(4*(B+1)))
  have pos : 0 < t := by unfold t; positivity
  have bound : t * (4*(B+1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have small : t < 1/2 := by nlinarith
  have g := splitGood t pos.le small
  have z := splitGood 0 le_rfl (by norm_num)
  refine ⟨split t,g,(reversal g.1 g.2).mpr ?_,z,?_,?_,?_,?_⟩
  · simp only [split]; nlinarith
  · intro e
    have u := (reversal z.1 z.2).mp e
    norm_num [split] at u
  · simp only [split]; ring
  · intro w
    exact lt_of_le_of_lt (close t pos.le w)
      (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  · intro x y h
    rw [← not_lt,globalSign g.1]
    simp only [split]
    have a := mul_le_mul_of_nonneg_left h pos.le
    have b := mul_nonneg (sq_nonneg t) (show 0 ≤ x^2+y^2 by positivity)
    nlinarith

theorem normalize (a b : ℝ) (h : 0 < a^2+b^2) :
    ∃ w : Query, ∀ s, response s a b = (a^2+b^2)*readout s w := by
  let t := Real.sqrt (a^2+b^2)
  have pos : 0 < t := by unfold t; positivity
  have k : t^2 = a^2+b^2 := Real.sq_sqrt h.le
  have unit : (a/t)^2+(b/t)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,k,div_self h.ne']
  refine ⟨⟨(a/t,b/t),unit⟩,?_⟩
  intro s
  simp only [readout,response]
  rw [← k]
  field_simp

/-- If the two axial and one bisector readings agree with an isotropic
    signal to within a quarter of its level, reversal is forced. -/
theorem certify (s : Shape) (ok : eligible s) (m : ℝ) (hm : 0 < m)
    (x : |s.p-m| ≤ m/4) (y : |s.q-m| ≤ m/4)
    (z : |(s.p+s.q)/2+s.r-m| ≤ m/4) : flips s := by
  rw [abs_le] at x y z
  apply (reversal ok.1 ok.2).mpr
  have a : 3*m/4 ≤ s.p := by linarith
  have b : 3*m/4 ≤ s.q := by linarith
  have c : -m/2 ≤ s.r := by linarith
  have d : s.r ≤ m/2 := by linarith
  have k := mul_le_mul a b (by positivity) ok.1.1
  nlinarith [mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr d)]

end DeepThought.FisherInverse
