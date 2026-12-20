import SlipSpeed

namespace DeepThought.HiddenTravel
open Complex DeepThought.SparseEar DeepThought.ClockOrbit DeepThought.ClockWords
open DeepThought.ClockPaths DeepThought.PhaseSlips DeepThought.SlipSpeed DeepThought.EnergyTail
noncomputable section

def originBank : X := ⟨zeroPhase,by intro j; simp [zeroPhase]⟩
def endBank : X := ⟨third,(finiteCriterion _).mp thirdExample.1⟩
abbrev Trip := Path originBank.val endBank.val

def hidden (p : Trip) (N : ℕ) :=
  ∀ j t, amp j * ‖linkValue (x:=originBank) (y:=endBank) p j t - 1‖ ≤ 2*amp N

def lifted (p : Trip) (g : C(unitInterval,ℝ)) :=
  g 0 = 0 ∧ ∀ t, Circle.exp (g t) = point 0 (p t) / point 0 originBank.val

theorem principal : (tone (2/3) 0).arg = Real.pi * (2/3) := by
  rw [tone,pow_zero,div_one,← log_im,log_exp]
  · simp
  · simp; linarith [Real.pi_pos]
  · simp; linarith [Real.pi_pos]

theorem endpoint (a : ℝ) (h : Circle.exp a = point 0 endBank.val) :
    Real.pi * (2/3) ≤ |a| := by
  have e := congrArg (fun z : Circle => (z:ℂ)) h
  change (Circle.exp a : ℂ) = tone (2/3) 0 at e
  rw [Circle.coe_exp] at e
  by_contra! l
  have b := abs_lt.mp l
  have u := congrArg Complex.arg e
  rw [principal,← log_im,log_exp] at u
  · simp at u; linarith
  · simp; linarith [Real.pi_pos]
  · simp; linarith [Real.pi_pos]

theorem avoid (p : Trip) (N : ℕ) (h : hidden p N) (j : ℕ) (l : j < N) (t : unitInterval) :
    mismatch (p t) j ≠ -1 := by
  intro e
  have u := h j t
  rw [linkValue,e,Circle.coe_neg,Circle.coe_one,show (-1:ℂ)-1 = -2 by ring,norm_neg,
    Complex.norm_ofNat] at u
  have b : amp N ≤ amp (j+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) l
  rw [show amp (j+1) = amp j / 2 by unfold amp; rw [pow_succ]; ring] at b
  linarith [DeepThought.EnergyTail.pos j]

theorem lowerCore (p : Trip) (N : ℕ) (h : ∀ j < N, ∀ t, mismatch (p t) j ≠ -1) (g : C(unitInterval,ℝ)) (hg : lifted p g) :
    4^N * (Real.pi * (2/3)) ≤ |g 1| := by
  choose f hz he using angles (x:=originBank) (y:=endBank) p
  have eq : (g : unitInterval → ℝ) = f 0 := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq g.continuous (f 0).continuous _ 0
      (hg.1.trans (hz 0).symm)
    exact funext fun t => (hg.2 t).trans (he 0 t).symm
  have a (j : ℕ) (hj : j ≤ N) : g 1 = 4^j * f j 1 := by
    induction j with
    | zero => simpa using congrFun eq 1
    | succ j ih =>
      rw [ih (by omega),angleStep (x:=originBank) (y:=endBank) p f hz he j
        (h j hj),pow_succ,mul_assoc]
  have b := he N 1
  rw [p.target,show point N originBank.val = 1 by apply Circle.ext; rfl,div_one] at b
  rw [a N le_rfl,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 4^N)]
  exact mul_le_mul_of_nonneg_left (endpoint _ b) (by positivity)

theorem lower (p : Trip) (N : ℕ) (h : hidden p N) (g : C(unitInterval,ℝ)) (hg : lifted p g) :
    4^N * (Real.pi * (2/3)) ≤ |g 1| := by
  exact lowerCore p N (avoid p N h) g hg

theorem stricter (p : Trip) (N : ℕ)
    (h : ∀ j t, amp j * ‖linkValue (x:=originBank) (y:=endBank) p j t - 1‖ < 2*amp N)
    (g : C(unitInterval,ℝ)) (hg : lifted p g) :
    4^(N+1) * (Real.pi * (2/3)) ≤ |g 1| := by
  apply lowerCore p _ _ g hg
  intro j hj t e
  have u := h j t
  rw [linkValue,e,Circle.coe_neg,Circle.coe_one,show (-1:ℂ)-1 = -2 by ring,norm_neg,
    Complex.norm_ofNat] at u
  have b : amp N ≤ amp j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

def serialTrip (N : ℕ) : Trip := route originBank endBank N

def angle0 (N : ℕ) : C(unitInterval,ℝ) :=
  ⟨fun t => Real.pi * clock (schedule originBank endBank N) 0 t,
    continuous_const.mul (continuousClock (schedule originBank endBank N) 0)⟩

theorem realizes (N : ℕ) : lifted (serialTrip N) (angle0 N) := by
  constructor
  · change Real.pi * clock (schedule originBank endBank N) 0 0 = 0
    rw [initial,mul_zero]
  intro t
  rw [show point 0 originBank.val = 1 by apply Circle.ext; rfl,div_one]
  apply Circle.ext
  rw [Circle.coe_exp]
  change exp (↑(Real.pi * clock (schedule originBank endBank N) 0 t)*I) =
    tone (clock (schedule originBank endBank N) 0 t) 0 * 1
  rw [tone,pow_zero,div_one,mul_one]

theorem exactTravel (N : ℕ) :
    angle0 N 1 = 4^N * (Real.pi * (2/3)) := by
  change Real.pi * clock (schedule originBank endBank N) 0 1 = _
  rw [finished _ 0 1 (by norm_num [cut]),schedule,max_eq_left (Nat.zero_le _)]
  unfold align
  have e : (endBank.val N).val.arg = Real.pi * (2/3) := principal
  have z : (originBank.val N).val.arg = 0 := arg_one
  rw [e,z]
  field_simp [Real.pi_ne_zero]
  ring

theorem sharp (N : ℕ) :
    IsLeast {r : ℝ | ∃ (p : Trip) (g : C(unitInterval,ℝ)), hidden p N ∧ lifted p g ∧ r = |g 1|}
      (4^N * (Real.pi * (2/3))) := by
  constructor
  · refine ⟨serialTrip N,angle0 N,weighted originBank endBank N,realizes N,?_⟩
    rw [exactTravel,abs_of_pos (by positivity)]
  · rintro r ⟨p,g,h,hg,rfl⟩
    exact lower p N h g hg

theorem eachTrip (p : Trip) : ∃ g, lifted p g := angles (x:=originBank) (y:=endBank) p 0

theorem forward (N : ℕ) : Monotone (angle0 N) := by
  have nonneg : 0 ≤ schedule originBank endBank N 0 := by
    unfold schedule
    rw [max_eq_left (Nat.zero_le _)]
    unfold align
    have e : (endBank.val N).val.arg = Real.pi * (2/3) := principal
    have z : (originBank.val N).val.arg = 0 := arg_one
    rw [e,z,zero_mul,zero_div,sub_zero]
    positivity
  intro t u h
  change Real.pi * clock (schedule originBank endBank N) 0 t ≤
    Real.pi * clock (schedule originBank endBank N) 0 u
  rw [clock,clock]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  apply mul_le_mul_of_nonneg_right _ nonneg
  unfold ramp
  exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right
    (sub_le_sub (show (t:ℝ) ≤ u from h) le_rfl) (sub_nonneg.mpr (PhaseSlips.ordered (Nat.lt_succ_self 0)).le)))

/-- Total variation bounded by R, tested on every finite ordered partition. -/
def travelBound (g : C(unitInterval,ℝ)) (R : ℝ) :=
  ∀ (t : ℕ → unitInterval) (n : ℕ), Monotone t → t 0 = 0 → t n = 1 →
    ∑ i ∈ Finset.range n, |g (t (i+1)) - g (t i)| ≤ R

theorem net (p : Trip) (g : C(unitInterval,ℝ)) (hg : lifted p g) (R : ℝ)
    (h : travelBound g R) : |g 1| ≤ R := by
  let t : ℕ → unitInterval := fun i => if i = 0 then 0 else 1
  have mono : Monotone t := by
    intro i j hij
    unfold t
    split <;> split <;> first | exact le_rfl | exact zero_le_one | omega
  simpa [t,hg.1] using h t 1 mono (by simp [t]) (by simp [t])

theorem minimum (N : ℕ) :
    IsLeast {R : ℝ | ∃ (p : Trip) (g : C(unitInterval,ℝ)),
      hidden p N ∧ lifted p g ∧ travelBound g R} (4^N * (Real.pi * (2/3))) := by
  constructor
  · refine ⟨serialTrip N,angle0 N,weighted originBank endBank N,realizes N,?_⟩
    intro t n ht h0 hn
    have e (i : ℕ) : 0 ≤ angle0 N (t (i+1)) - angle0 N (t i) :=
      sub_nonneg.mpr (forward N (ht (Nat.le_succ i)))
    simp only [abs_of_nonneg (e _)]
    rw [Finset.sum_range_sub (fun i => angle0 N (t i)),h0,hn,(realizes N).1,exactTravel,sub_zero]
  · rintro R ⟨p,g,h,hg,hR⟩
    exact (lower p N h g hg).trans (net p g hg R hR)

theorem staircase (N : ℕ) (ε : ℝ) (lo : amp N ≤ ε) (hi : ε < 2*amp N) :
    IsLeast {R : ℝ | ∃ (p : Trip) (g : C(unitInterval,ℝ)),
      (∀ j t, amp j * ‖linkValue (x:=originBank) (y:=endBank) p j t - 1‖ ≤ ε) ∧
      lifted p g ∧ travelBound g R} (4^(N+1) * (Real.pi * (2/3))) := by
  constructor
  · obtain ⟨p,g,h,hg,hR⟩ := (minimum (N+1)).1
    refine ⟨p,g,fun j t => (h j t).trans ?_,hg,hR⟩
    rw [show 2*amp (N+1) = amp N by unfold amp; rw [pow_succ]; ring]
    exact lo
  · rintro R ⟨p,g,h,hg,hR⟩
    exact (stricter p N (fun j t => (h j t).trans_lt hi) g hg).trans (net p g hg R hR)

end
end DeepThought.HiddenTravel
