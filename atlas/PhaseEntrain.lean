import PhaseMoving
namespace DeepThought.PhaseEntrain
open DeepThought.PhaseSigns DeepThought.PhaseMargin DeepThought.PhaseContrast
open DeepThought.PhaseRingRead DeepThought.PhaseTrigger DeepThought.PhaseControl
open DeepThought.PhaseMoving Real
noncomputable section

abbrev Field := I → ℝ
def mean (v : Field) := (∑ i, v i)/8
def center (v : Field) (i : I) := v i - mean v
def phase (x ω : Field) (g t : ℝ) (i : I) :=
  mean x + t*mean ω + center ω i/g + exp (-g*t)*(center x i-center ω i/g)

theorem centered (x : Field) : ∑ i, center x i = 0 := by
  simp [center,Finset.sum_sub_distrib,I,mean]
  ring

theorem collective (x ω : Field) (g t : ℝ) :
    mean (phase x ω g t) = mean x + t*mean ω := by
  unfold mean at *
  change (∑ i, (mean x + t*mean ω + center ω i/g +
    exp (-g*t)*(center x i-center ω i/g)))/8 = mean x + t*mean ω
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    ← Finset.sum_div,centered,Finset.sum_const,Finset.card_univ]
  norm_num [I]; ring

theorem initial (x ω : Field) (g : ℝ) : phase x ω g 0 = x := by
  funext i; simp [phase,center]

theorem law (x ω : Field) (g t : ℝ) (hg : 0 < g) (i : I) :
    HasDerivAt (fun s => phase x ω g s i)
      (ω i + g*(mean (phase x ω g t) - phase x ω g t i)) t := by
  have e := (((hasDerivAt_id' t).const_mul (-g)).exp).mul_const (center x i-center ω i/g)
  have d := ((((hasDerivAt_id' t).mul_const (mean ω)).const_add (mean x)).add_const
    (center ω i/g)).add e
  rw [collective]
  convert d using 1 <;> try rfl
  unfold phase center
  field_simp
  ring

theorem gap (x ω : Field) (g t : ℝ) (i j : I) :
    phase x ω g t i - phase x ω g t j =
      (ω i-ω j)/g + exp (-g*t)*(x i-x j-(ω i-ω j)/g) := by
  unfold phase center; ring

theorem captured (x ω : Field) (g T : ℝ) (hg : 0 < g) (i j : I)
    (detune : |ω i-ω j| ≤ g/2)
    (settle : exp (-g*T)*|x i-x j-(ω i-ω j)/g| ≤ 1/5)
    (t : ℝ) (later : T ≤ t) :
    3/4 ≤ cos (phase x ω g t i - phase x ω g t j) := by
  have small : |(ω i-ω j)/g| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hg,div_le_iff₀ hg]; linarith
  have dec : exp (-g*t) ≤ exp (-g*T) := exp_le_exp.mpr (by nlinarith)
  have bound : |phase x ω g t i - phase x ω g t j| ≤ 7/10 := by
    rw [gap]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (exp_pos _)]
    linarith [(mul_le_mul_of_nonneg_right dec (abs_nonneg (x i-x j-(ω i-ω j)/g))).trans settle]
  have sq := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs] at sq
  linarith [one_sub_sq_div_two_le_cos (x := phase x ω g t i - phase x ω g t j)]

theorem deadline (x ω : Field) (g : ℝ) (hg : 0 < g) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ i j, exp (-g*T)*|x i-x j-(ω i-ω j)/g| ≤ 1/5 := by
  let d (p : I × I) := |x p.1-x p.2-(ω p.1-ω p.2)/g|
  let D := ∑ p, d p
  have dn (p) : 0 ≤ d p := abs_nonneg _
  have pos : 0 ≤ D := Finset.sum_nonneg (fun i _ => dn i)
  refine ⟨log (1+5*D)/g,div_nonneg (log_nonneg (by linarith)) hg.le,?_⟩
  intro i j
  have h : d (i,j) ≤ D := Finset.single_le_sum (f := d) (fun p _ => dn p) (Finset.mem_univ _)
  rw [neg_mul,mul_div_cancel₀ _ hg.ne',exp_neg,exp_log (by linarith),inv_mul_le_iff₀ (by linarith)]
  change d (i,j) ≤ _
  linarith

theorem restart (x ω : Field) (g t u : ℝ) :
    phase (phase x ω g t) ω g u = phase x ω g (t+u) := by
  funext i
  simp only [phase,center,collective,mul_add,exp_add]
  ring

theorem reversible (x ω : Field) (g t : ℝ) :
    phase (phase x ω g t) ω g (-t) = x := by
  rw [restart,add_neg_cancel,initial]

theorem ready {V : C(Domain,ℂ)} {H : I → C(Domain,ℝ)} (h : Valid V H)
    (reading : Domain → ℝ) (error : ∀ p, |reading p - ‖V p‖| ≤ 1/512)
    (z : Circle) (ok : accepts reading z)
    (x ω : Field) (g : ℝ) (hg : 0 < g)
    (spread : ∀ i, |ω i-ω (i+1)| ≤ g/2) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, ∀ (s : Pattern) (i : I) (err : ℝ), |err| ≤ 1/1024 →
      ∀ d : Data, let p := (chooseTime reading z,z)
                  run i err 1 (drive (phase x ω g t) (memory H p s)) d =
                    answer H p s i d := by
  obtain ⟨T,pos,e⟩ := deadline x ω g hg
  refine ⟨T,pos,?_⟩
  intro t ht s i err noise d
  exact mismatch h reading error z ok s i err noise d (phase x ω g t)
    (captured x ω g T hg i (i+1) (spread i) (e _ _) t ht)
end
end DeepThought.PhaseEntrain
