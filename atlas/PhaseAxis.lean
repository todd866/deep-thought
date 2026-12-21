import PhaseMoving
namespace DeepThought.PhaseAxis
open DeepThought.PhaseSigns DeepThought.PhaseMargin DeepThought.PhaseContrast
open DeepThought.PhaseRingRead DeepThought.PhaseTrigger DeepThought.PhaseControl
open DeepThought.PhaseMoving Real
noncomputable section

def torque (g a : ℝ) := -g/2 * sin (2*a)
def offset (b : Bool) : ℝ := if b then π else 0
def residual (g x t : ℝ) := x * exp (-g*t)
def carrier (ω g x : ℝ) (b : Bool) (t : ℝ) :=
  ω*t + arctan (residual g x t) + offset b

theorem blind (g a : ℝ) (b : Bool) : torque g (a + offset b) = torque g a := by
  cases b <;> simp [torque,offset,mul_add,sin_add_two_pi]

theorem force (g x : ℝ) : torque g (arctan x) = -g*x/(1+x^2) := by
  rw [torque,sin_two_mul,sin_arctan,cos_arctan]
  have p : 0 < 1+x^2 := by positivity
  field_simp
  rw [sq_sqrt p.le]

theorem evolution (ω g x : ℝ) (b : Bool) (t : ℝ) :
    HasDerivAt (carrier ω g x b) (ω + torque g (carrier ω g x b t - ω*t)) t := by
  have e := ((((hasDerivAt_id' t).const_mul (-g)).exp.const_mul x).arctan)
  have d := (((hasDerivAt_id' t).const_mul ω).add e).add_const (offset b)
  rw [show carrier ω g x b t - ω*t = arctan (residual g x t) + offset b by unfold carrier; ring,
    blind,force]
  convert d using 1 <;> first | rfl | simp only [residual]; ring

theorem basin (ω g x t : ℝ) (b : Bool) :
    (0 < cos (carrier ω g x b t - ω*t)) ↔ b = false := by
  rw [show carrier ω g x b t - ω*t = arctan (residual g x t) + offset b by unfold carrier; ring]
  have pos : 0 < cos (arctan (residual g x t)) := by rw [cos_arctan]; positivity
  cases b <;> simp [offset,pos,not_lt.mpr pos.le]

theorem aligned (x y : ℝ) (hx : |x| ≤ 1/3) (hy : |y| ≤ 1/3) :
    3/4 ≤ cos (arctan x-arctan y) := by
  have ax := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have ay := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at ax ay
  have px : 0 < 1+x^2 := by positivity
  have py : 0 < 1+y^2 := by positivity
  have sx : √(1+x^2) ≤ 16/15 := by
    nlinarith [sq_sqrt px.le,sqrt_nonneg (1+x^2)]
  have sy : √(1+y^2) ≤ 16/15 := by
    nlinarith [sq_sqrt py.le,sqrt_nonneg (1+y^2)]
  have k := mul_le_mul sx sy (sqrt_nonneg _) (by norm_num)
  rw [cos_sub,sin_arctan,sin_arctan,cos_arctan,cos_arctan,
    div_mul_div_comm,div_mul_div_comm,← add_div,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x+y)]

theorem settle (g : ℝ) (hg : 0 < g) (x : I → ℝ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, ∀ i, |residual g (x i) t| ≤ 1/3 := by
  let D := ∑ i, |x i|
  have dn : 0 ≤ D := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine ⟨log (1+3*D)/g,div_nonneg (log_nonneg (by linarith)) hg.le,?_⟩
  intro t ht i
  have hi : |x i| ≤ D := Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have r := (div_le_iff₀ hg).mp ht
  have e : 1+3*D ≤ exp (g*t) := by rw [← log_le_iff_le_exp (by linarith)]; linarith
  rw [residual,abs_mul,abs_of_pos (exp_pos _),neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith

def state (ω g : ℝ) (x : I → ℝ) (s : Pattern) (t : ℝ) (i : I) :=
  carrier ω g (x i) (s i) t

theorem internal (ω g : ℝ) (x : I → ℝ) (anchor : x 0 = 0)
    (s : Pattern) (t : ℝ) (i : I) :
    HasDerivAt (fun u => state ω g x s u i)
      (ω + torque g (state ω g x s t i - state ω g x s t 0)) t := by
  have r : state ω g x s t 0 = ω*t + offset (s 0) := by
    simp [state,carrier,residual,anchor]
  rw [r,show state ω g x s t i - (ω*t+offset (s 0)) =
    state ω g x s t i - ω*t - offset (s 0) by ring]
  have f (a : ℝ) : torque g (a-offset (s 0)) = torque g a := by
    simpa using (blind g (a-offset (s 0)) (s 0)).symm
  rw [f]
  exact evolution ω g (x i) (s i) t

theorem represented (ω g : ℝ) (x : I → ℝ) (s : Pattern) (t : ℝ)
    (H : I → C(Domain,ℝ)) (p : Domain) :
    drive (state ω g x s t) (input (fun j => H j p)) =
    drive (fun i => ω*t + arctan (residual g (x i) t)) (memory H p s) := by
  funext i
  cases e : s i <;>
    simp [state,carrier,drive,input,turn,offset,e,memory,sample_eq,signed,cos_add_pi,sin_add_pi]

theorem operating {V : C(Domain,ℂ)} {H : I → C(Domain,ℝ)} (h : Valid V H)
    (reading : Domain → ℝ) (error : ∀ p, |reading p - ‖V p‖| ≤ 1/512)
    (z : Circle) (ok : accepts reading z) (ω g : ℝ) (hg : 0 < g)
    (x : I → ℝ) (anchor : x 0 = 0) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t ≥ T, ∀ (s : Pattern) (i : I),
      HasDerivAt (fun u => state ω g x s u i)
        (ω + torque g (state ω g x s t i - state ω g x s t 0)) t ∧
      ∀ err : ℝ, |err| ≤ 1/1024 → ∀ d : Data, let p := (chooseTime reading z,z)
        run i err 1 (drive (state ω g x s t) (input (fun j => H j p))) d =
          answer H p s i d := by
  obtain ⟨T,pos,e⟩ := settle g hg x
  refine ⟨T,pos,?_⟩
  intro t ht s i
  refine ⟨internal ω g x anchor s t i,?_⟩
  intro err noise d
  dsimp only
  rw [represented]
  let φ := fun j => ω*t + arctan (residual g (x j) t)
  have a : 3/4 ≤ cos (φ i - φ (i+1)) := by
    unfold φ
    rw [add_sub_add_left_eq_sub]
    exact aligned _ _ (e t ht _) (e t ht _)
  exact mismatch h reading error z ok s i err noise d φ a
end
end DeepThought.PhaseAxis
