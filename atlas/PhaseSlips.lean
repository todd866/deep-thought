import ClockPaths

namespace DeepThought.PhaseSlips
open Complex DeepThought.SparseEar DeepThought.ClockOrbit DeepThought.ClockWords
open DeepThought.ClockPaths
open DeepThought.ClockPrecision (Phases)
noncomputable section

def point (j : ℕ) (q : Phases ℕ) : Circle :=
  ⟨(q j).val,by
    change (q j).val ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,(q j).property]⟩

def mismatch (q : Phases ℕ) (j : ℕ) := point j q / point (j+1) q ^ 4

theorem linked (x : X) (j : ℕ) : mismatch x.val j = 1 := by
  change atMode j x / atMode (j+1) x ^ 4 = 1
  rw [link x j]; simp

variable {x y : X}

theorem angles (p : Path x.val y.val) (j : ℕ) :
    ∃ f : C(unitInterval,ℝ), f 0 = 0 ∧
      ∀ t, Circle.exp (f t) = point j (p t) / point j x.val := by
  have c : Continuous (point j) := by
    unfold point
    exact (continuous_apply j).subtype_val.subtype_mk _
  let g : C(unitInterval,Circle) := ⟨_,(c.comp p.continuous).div_const (point j x.val)⟩
  have e : g 0 = Circle.exp 0 := by simp [g]
  have cov := Circle.isCoveringMap_exp
  exact ⟨cov.liftPath g 0 e,cov.liftPath_zero g 0 e,
    fun t => congrFun (cov.liftPath_lifts g 0 e) t⟩

theorem noTurn (f : unitInterval → ℝ) (c : Continuous f) (a : f 0 = 0)
    (b : Circle.exp (f 1) = 1) (avoid : ∀ t, Circle.exp (f t) ≠ -1) : f 1 = 0 := by
  have pi : Circle.exp Real.pi = -1 := by
    apply Circle.ext
    rw [Circle.coe_exp,exp_pi_mul_I,Circle.coe_neg,Circle.coe_one]
  have lo : -Real.pi < f 1 := by
    by_contra! h
    obtain ⟨t,ht⟩ := intermediate_value_univ 1 0 c
      (show -Real.pi ∈ Set.Icc (f 1) (f 0) from ⟨h,by linarith [Real.pi_pos]⟩)
    apply avoid t
    rw [ht,Circle.exp_neg,pi]; simp
  have hi : f 1 < Real.pi := by
    by_contra! h
    obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 c
      (show Real.pi ∈ Set.Icc (f 0) (f 1) from ⟨by linarith [Real.pi_pos],h⟩)
    exact avoid t (ht ▸ pi)
  have e := congrArg (fun z : Circle => (z:ℂ)) b
  change (Circle.exp (f 1) : ℂ) = (↑(1:Circle) : ℂ) at e
  rw [Circle.coe_exp,Circle.coe_one] at e
  have l := log_exp (x:=↑(f 1)*I) (by simpa using lo) (by simpa using hi.le)
  rw [e,log_one] at l
  simpa using (congrArg Complex.im l.symm)

theorem angleStep (p : Path x.val y.val) (f : ℕ → C(unitInterval,ℝ))
    (hz : ∀ j, f j 0 = 0)
    (he : ∀ j t, Circle.exp (f j t) = point j (p t) / point j x.val)
    (j : ℕ) (avoid : ∀ t, mismatch (p t) j ≠ -1) : f j 1 = 4*f (j+1) 1 := by
  let d := fun t => f j t - 4*f (j+1) t
  have r (t) : Circle.exp (d t) = mismatch (p t) j := by
    unfold d mismatch
    rw [Circle.exp_sub,show 4*f (j+1) t = (4:ℕ) • f (j+1) t by simp [nsmul_eq_mul],
      Circle.exp_nsmul,he,he,div_pow]
    have a : point j x.val = point (j+1) x.val ^ 4 := link x j
    rw [a,div_div_div_cancel_right]
  exact sub_eq_zero.mp (noTurn d (by unfold d; fun_prop) (by simp [d,hz])
    (by rw [r,p.target,linked]) (fun t => by rw [r]; exact avoid t))

theorem unavoidable (p : Path x.val y.val) (different : ¬ Joined x y) (N : ℕ) :
    ∃ j ≥ N, ∃ t, mismatch (p t) j = -1 := by
  by_contra! avoid
  choose f hz he using angles (x:=x) (y:=y) p
  have step (j : ℕ) (hj : N ≤ j) : f j 1 = 4*f (j+1) 1 := by
    exact angleStep (x:=x) (y:=y) p f hz he j (avoid j hj)
  let s := f N 1 * 4^N / Real.pi
  have tail (j : ℕ) (hj : N ≤ j) : Real.pi*s/4^j = f j 1 := by
    induction j, hj using Nat.le_induction with
    | base => unfold s; field_simp [Real.pi_ne_zero]
    | succ k hk ih =>
      rw [pow_succ,← div_div,ih]; linarith [step k hk]
  have matchTail (j : ℕ) (hj : N ≤ j) :
      (y.val j).val = tone s j * (x.val j).val := by
    have h := he j 1
    rw [p.target] at h
    have e := congrArg (fun z : Circle => (z:ℂ)) h
    change (Circle.exp (f j 1) : ℂ) = ((point j y.val / point j x.val : Circle) : ℂ) at e
    rw [Circle.coe_exp,Circle.coe_div] at e
    have nz : (x.val j).val ≠ 0 := norm_ne_zero_iff.mp (by rw [(x.val j).property]; norm_num)
    rw [tone,tail j hj]
    exact ((eq_div_iff nz).mp e).symm
  apply different
  apply (paths x y).mpr
  refine ⟨s,fun j => ?_⟩
  rcases le_total N j with h|h
  · exact matchTail j h
  · induction h using Nat.decreasingInduction with
    | self => exact matchTail _ le_rfl
    | of_succ k _ ih => rw [y.property k,ih,mul_pow,← chain,← x.property k]

/-- Successive ramps have disjoint interiors and accumulate only at t = 1. -/
def cut (j : ℕ) : ℝ := 1 - (1/2:ℝ)^j

theorem ordered : StrictMono cut := by
  apply strictMono_nat_of_lt_succ
  intro j
  unfold cut
  rw [pow_succ]
  linarith [show 0 < (1/2:ℝ)^j by positivity]

def ramp (j : ℕ) (t : unitInterval) :=
  max 0 (min 1 (((t:ℝ) - cut j)/(cut (j+1) - cut j)))

theorem before (j : ℕ) (t : unitInterval) (h : (t:ℝ) ≤ cut j) : ramp j t = 0 :=
  max_eq_left (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr h) (sub_nonneg.mpr (ordered (Nat.lt_succ_self j)).le)))

theorem after (j : ℕ) (t : unitInterval) (h : cut (j+1) ≤ (t:ℝ)) : ramp j t = 1 := by
  unfold ramp
  rw [min_eq_left ((one_le_div (sub_pos.mpr (ordered (Nat.lt_succ_self j)))).mpr
    (by linarith)),max_eq_right zero_le_one]

def clock (s : ℕ → ℝ) : ℕ → unitInterval → ℝ
  | 0,t => ramp 0 t * s 0
  | j+1,t => clock s j t + ramp (j+1) t * (s (j+1) - s j)

theorem continuousClock (s : ℕ → ℝ) (j : ℕ) : Continuous (clock s j) := by
  have c (k : ℕ) : Continuous (ramp k) := by unfold ramp; fun_prop
  induction j with
  | zero => exact (c 0).mul continuous_const
  | succ j ih => exact ih.add ((c _).mul continuous_const)

theorem finished (s : ℕ → ℝ) (j : ℕ) (t : unitInterval) (h : cut (j+1) ≤ (t:ℝ)) :
    clock s j t = s j := by
  induction j with
  | zero => rw [clock,after _ _ h,one_mul]
  | succ j ih =>
    rw [clock,after _ _ h,ih ((ordered (Nat.lt_succ_self _)).le.trans h)]
    ring

theorem initial (s : ℕ → ℝ) (j : ℕ) : clock s j 0 = 0 := by
  have a (k : ℕ) : ramp k 0 = 0 := before k 0 (by
    have h := ordered.monotone (Nat.zero_le k)
    simpa [cut] using h)
  induction j with
  | zero => rw [clock,a,zero_mul]
  | succ j ih => rw [clock,ih,a,zero_mul,add_zero]

def schedule (x y : X) (N j : ℕ) :=
  align y.val (max N j) - align x.val (max N j)

theorem hit (x y : X) (N j : ℕ) :
    (flow x (schedule x y N j)).val j = y.val j := by
  apply Subtype.ext
  change tone (schedule x y N j) j * (x.val j).val = (y.val j).val
  rw [← prefixMatch x.val x.property (max N j) j (le_max_right _ _),← addTone]
  unfold schedule
  rw [sub_add_cancel,prefixMatch y.val y.property _ _ (le_max_right _ _)]

def route (x y : X) (N : ℕ) : Path x.val y.val where
  toFun t j := (flow x (clock (schedule x y N) j t)).val j
  continuous_toFun := by
    apply continuous_pi
    intro j
    exact (continuous_apply j).comp ((motion x).comp (continuousClock _ j)).subtype_val
  source' := by
    funext j
    rw [initial,start]
  target' := by
    funext j
    rw [finished _ j 1 (by
      change 1 - (1/2:ℝ)^(j+1) ≤ 1
      linarith [show 0 < (1/2:ℝ)^(j+1) by positivity]),hit]

theorem active (x y : X) (N j : ℕ) (t : unitInterval)
    (h : mismatch (route x y N t) j ≠ 1) :
    N ≤ j ∧ cut (j+1) < (t:ℝ) ∧ (t:ℝ) < cut (j+2) := by
  let s := schedule x y N
  have e (k : ℕ) : point k (route x y N t) = atMode k (flow x (clock s k t)) := rfl
  have same : clock s (j+1) t ≠ clock s j t := by
    intro a
    apply h
    rw [mismatch,e,e,a,link _ j]; simp
  refine ⟨?_,?_,?_⟩
  · by_contra! l
    have eq : s (j+1) = s j := by
      unfold s schedule
      rw [max_eq_left l,max_eq_left l.le]
    apply same
    rw [clock,eq,sub_self,mul_zero,add_zero]
  · by_contra! l
    apply same
    rw [clock,before _ _ l,zero_mul,add_zero]
  · by_contra! l
    have done (k : ℕ) (le : k ≤ j+1) : point k (route x y N t) = atMode k y := by
      rw [e,finished _ _ _ ((ordered.monotone (Nat.succ_le_succ le)).trans l)]
      apply Circle.ext
      have a := congrArg Subtype.val (hit x y N k)
      exact a
    apply h
    rw [mismatch,done j (by omega),done (j+1) le_rfl,link y j]; simp

theorem serial (x y : X) (N : ℕ) (t : unitInterval) :
    Set.Subsingleton {j | mismatch (route x y N t) j ≠ 1} := by
  intro i hi j hj
  have a := active x y N i t hi
  have b := active x y N j t hj
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim ((ordered.monotone (show i+2 ≤ j+1 by omega)).not_gt
      (b.2.1.trans a.2.2))
  · exact l
  · exact False.elim ((ordered.monotone (show j+2 ≤ i+1 by omega)).not_gt
      (a.2.1.trans b.2.2))

open DeepThought.EnergyTail in
theorem weighted (x y : X) (N j : ℕ) (t : unitInterval) :
    amp j * ‖(mismatch (route x y N t) j : ℂ) - 1‖ ≤ 2*amp N := by
  by_cases h : mismatch (route x y N t) j = 1
  · rw [h,Circle.coe_one,sub_self,norm_zero,mul_zero]
    unfold amp; positivity
  have a : amp j ≤ amp N := pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (active x y N j t h).1
  have b := norm_sub_le (mismatch (route x y N t) j : ℂ) 1
  rw [Circle.norm_coe,norm_one] at b
  exact (mul_le_mul_of_nonneg_left b (DeepThought.EnergyTail.pos j).le).trans (by linarith)

/-- Every final interval of this route contains a full mismatch. -/
theorem late (different : ¬ Joined x y) (N : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ (j : ℕ) (t : unitInterval), 1-δ < (t:ℝ) ∧ (t:ℝ) < 1 ∧ mismatch (route x y N t) j = -1 := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1 (lim.eventually (gt_mem_nhds hd))
  obtain ⟨j,hj,t,hitSlip⟩ := unavoidable (route x y N) different K
  have ne : mismatch (route x y N t) j ≠ 1 := by
    rw [hitSlip]
    intro bad
    have a := congrArg (fun z : Circle => (z:ℂ)) bad
    change ((↑(-1:Circle)):ℂ) = ↑(1:Circle) at a
    rw [Circle.coe_neg,Circle.coe_one] at a
    norm_num at a
  have b := (active x y N j t ne).2
  unfold cut at b
  exact ⟨j,t,by linarith [hK (j+1) (by omega)],by
    linarith [show 0 < (1/2:ℝ)^(j+2) by positivity],hitSlip⟩

end
end DeepThought.PhaseSlips
