import PhaseAxis
namespace DeepThought.PhaseDetunedAxis
open DeepThought.PhaseSigns DeepThought.PhaseMargin DeepThought.PhaseContrast
open DeepThought.PhaseRingRead DeepThought.PhaseTrigger DeepThought.PhaseControl
open DeepThought.PhaseMoving DeepThought.PhaseAxis Real
noncomputable section

def bias (g r : ℝ) := g*r/(1+r^2)
def rate (g r : ℝ) := g*(1-r^2)/(1+r^2)
def y (g r x t : ℝ) := x*exp (-(rate g r)*t)
def ratio (g r x t : ℝ) := (r+y g r x t)/(1+r*y g r x t)
def wave (ω g r x : ℝ) (b : Bool) (t : ℝ) :=
  ω*t + arctan (ratio g r x t) + offset b

theorem tune (g δ : ℝ) (h : |δ| ≤ 4*g/17) :
    ∃ r, |r| ≤ 1/4 ∧ bias g r = δ := by
  have c : Continuous (bias g) := by unfold bias; fun_prop (disch := intros; positivity)
  obtain ⟨r,e,q⟩ := intermediate_value_Icc (by norm_num : -(1/4:ℝ) ≤ 1/4) c.continuousOn
    (show δ ∈ Set.Icc (bias g (-(1/4))) (bias g (1/4)) by
      unfold bias; ring_nf; constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2])
  exact ⟨r,abs_le.mpr e,q⟩

theorem decay (g r : ℝ) (hg : 0 < g) (hr : |r| ≤ 1/4) : 4*g/5 ≤ rate g r := by
  have q := pow_le_pow_left₀ (abs_nonneg _) hr 2
  rw [sq_abs] at q
  rw [rate,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left q hg.le]

theorem safe (g r x t : ℝ) (hg : 0 < g) (hr : |r| ≤ 1/4)
    (hx : |x| ≤ 1) (ht : 0 ≤ t) : 0 < 1+r*y g r x t := by
  have l : exp (-(rate g r)*t) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [decay g r hg hr]) ht)
  have a : |y g r x t| ≤ 1 := by
    rw [y,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans (by rw [one_mul]; exact l)
  have b := mul_le_mul hr a (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at b
  linarith [(abs_le.mp b).1]

theorem tangent (g r x t : ℝ) (p : 0 < 1+r*y g r x t) :
    HasDerivAt (ratio g r x)
      (bias g r*(1+ratio g r x t ^2)-g*ratio g r x t) t := by
  have e : HasDerivAt (y g r x) (y g r x t * (-rate g r)) t := by
    convert (((hasDerivAt_id' t).const_mul (-rate g r)).exp.const_mul x) using 1 <;>
      first | rfl | unfold y; ring
  have d := (e.const_add r).div ((e.const_mul r).const_add 1) p.ne'
  convert d using 1 <;> try rfl
  unfold ratio bias rate
  have u : 0 < 1+r^2 := by positivity
  field_simp
  ring

theorem law (ω g r x t : ℝ) (b : Bool) (hg : 0 < g) (hr : |r| ≤ 1/4)
    (hx : |x| ≤ 1) (ht : 0 ≤ t) :
    HasDerivAt (wave ω g r x b) (ω+bias g r + torque g (wave ω g r x b t - ω*t)) t := by
  have e := (tangent g r x t (safe g r x t hg hr hx ht)).arctan
  have d := (((hasDerivAt_id' t).const_mul ω).add e).add_const (offset b)
  rw [show wave ω g r x b t - ω*t = arctan (ratio g r x t) + offset b by unfold wave; ring,
    PhaseAxis.blind,force]
  convert d using 1 <;> try rfl
  have u : 0 < 1+ratio g r x t ^ 2 := by positivity
  field_simp
  ring

theorem close (g r x t : ℝ) (hg : 0 < g) (hr : |r| ≤ 1/4)
    (hx : |x| ≤ 1) (ht : 5*log 16/(4*g) ≤ t) : |ratio g r x t| ≤ 1/3 := by
  have z := (div_le_iff₀ (by positivity : 0 < 4*g)).mp ht
  have tn : 0 ≤ t := le_trans (div_nonneg (mul_nonneg (by norm_num)
    (log_nonneg (by norm_num))) (by positivity)) ht
  have l : exp (-(rate g r)*t) ≤ 1/16 := by
    rw [neg_mul,exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [← log_le_iff_le_exp (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right (decay g r hg hr) tn]
  have a : |y g r x t| ≤ 1/16 := by
    rw [y,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans (by rw [one_mul]; exact l)
  have b := mul_le_mul hr a (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at b
  rw [ratio,abs_div,abs_of_pos (safe g r x t hg hr hx tn),div_le_iff₀ (safe g r x t hg hr hx tn)]
  linarith [abs_add_le r (y g r x t),(abs_le.mp b).1]
def array (ν r x : I → ℝ) (g : ℝ) (s : Pattern) (t : ℝ) (i : I) :=
  wave (ν 0) g (r i) (x i) (s i) t

theorem select (ν : I → ℝ) (g : ℝ) (hg : 0 < g)
    (band : ∀ i, |ν i-ν 0| ≤ 4*g/17) :
    ∃ r : I → ℝ, r 0 = 0 ∧ (∀ i, |r i| ≤ 1/4) ∧ ∀ i, ν 0 + bias g (r i) = ν i := by
  choose r hr e using fun i => tune g _ (band i)
  have h := e 0
  rw [bias,sub_self,div_eq_zero_iff] at h
  have q : r 0 = 0 := by
    rcases h with l|l
    · exact (mul_eq_zero.mp l).resolve_left hg.ne'
    · nlinarith [sq_nonneg (r 0)]
  exact ⟨r,q,hr,fun i => by rw [e]; ring⟩

theorem internalLaw (ν r x : I → ℝ) (g : ℝ) (hg : 0 < g)
    (hr : ∀ i, |r i| ≤ 1/4) (hx : ∀ i, |x i| ≤ 1)
    (r0 : r 0 = 0) (x0 : x 0 = 0) (e : ∀ i, ν 0 + bias g (r i) = ν i)
    (s : Pattern) (t : ℝ) (ht : 0 ≤ t) (i : I) :
    HasDerivAt (fun u => array ν r x g s u i)
      (ν i + torque g (array ν r x g s t i - array ν r x g s t 0)) t := by
  have v : array ν r x g s t 0 = ν 0*t + offset (s 0) := by
    simp [array,wave,ratio,y,x0,r0]
  have f (a : ℝ) : torque g (a-offset (s 0)) = torque g a := by
    simpa using (PhaseAxis.blind g (a-offset (s 0)) (s 0)).symm
  rw [v,← sub_sub,f,← e i]
  exact law _ _ _ _ _ _ hg (hr i) (hx i) ht

theorem ready {V : C(Domain,ℂ)} {H : I → C(Domain,ℝ)} (h : Valid V H)
    (reading : Domain → ℝ) (error : ∀ p, |reading p - ‖V p‖| ≤ 1/512)
    (z : Circle) (ok : accepts reading z)
    (ν r x : I → ℝ) (g : ℝ) (hg : 0 < g)
    (hr : ∀ i, |r i| ≤ 1/4) (hx : ∀ i, |x i| ≤ 1)
    (s : Pattern) (t : ℝ) (ht : 5*log 16/(4*g) ≤ t) (i : I)
    (err : ℝ) (noise : |err| ≤ 1/1024) (d : Data) :
    let p := (chooseTime reading z,z)
    run i err 1 (drive (array ν r x g s t) (input (fun j => H j p))) d =
      answer H p s i d := by
  let φ := fun j => ν 0*t + arctan (ratio g (r j) (x j) t)
  have rep (p : Domain) : drive (array ν r x g s t) (input (fun j => H j p)) =
      drive φ (memory H p s) := by
    funext j
    cases b : s j <;>
      simp [array,wave,drive,input,turn,offset,b,memory,sample_eq,signed,φ,cos_add_pi,sin_add_pi]
  dsimp only
  rw [rep]
  have a : 3/4 ≤ cos (φ i - φ (i+1)) := by
    unfold φ
    rw [add_sub_add_left_eq_sub]
    exact aligned _ _ (close _ _ _ _ hg (hr i) (hx i) ht)
      (close _ _ _ _ hg (hr _) (hx _) ht)
  exact mismatch h reading error z ok s i err noise d φ a

theorem initialRange (g r u : ℝ) (hr : |r| ≤ 1/4) (hu : |u| ≤ 1) :
    ∃ x, |x| ≤ 1 ∧ ratio g r x 0 = u := by
  have p : 0 < 1-r*u := by
    have q := mul_le_mul hr hu (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at q
    linarith [(abs_le.mp q).2]
  have r2 := pow_le_pow_left₀ (abs_nonneg _) hr 2
  have u2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at r2 u2
  have c : 0 < 1-r^2 := by linarith
  refine ⟨(u-r)/(1-r*u),?_,?_⟩
  · rw [abs_div,abs_of_pos p,div_le_iff₀ p]
    nlinarith [mul_nonneg c.le (show 0 ≤ 1-u^2 by linarith),sq_abs (u-r),abs_nonneg (u-r)]
  · simp only [ratio,y,mul_zero,exp_zero,mul_one]
    have n : 1+r*((u-r)/(1-r*u)) = (1-r^2)/(1-r*u) := by field_simp; ring
    rw [n,div_eq_iff (div_pos c p).ne']
    field_simp
    ring

theorem lockLimit (g a δ : ℝ) (hg : 0 < g) (constant : δ + torque g a = 0) :
    |δ| ≤ g/2 := by
  unfold torque at constant
  rw [abs_le]
  constructor <;> nlinarith [neg_one_le_sin (2*a),sin_le_one (2*a)]
end
end DeepThought.PhaseDetunedAxis
