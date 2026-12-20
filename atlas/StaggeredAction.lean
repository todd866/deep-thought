import PhaseAction

namespace DeepThought.StaggeredAction
open Complex DeepThought.PhaseSlips DeepThought.SlipSpeed DeepThought.EnergyTail
open DeepThought.HiddenTravel DeepThought.PhaseAction
noncomputable section

def tent (t : unitInterval) : ℝ := min (t:ℝ) (1-t)
def skew (N : ℕ) (c : ℝ) (j : ℕ) := c * amp (max N j)
def wave (N : ℕ) (c : ℝ) : Angles := fun j =>
  ⟨fun t => ((t:ℝ) + skew N c j * tent t)*turn N j, by unfold tent; fun_prop⟩

def trip (N : ℕ) (c : ℝ) : Trip where
  toFun t j := ⟨(Circle.exp (wave N c j t) : ℂ),Circle.norm_coe _⟩
  continuous_toFun := by
    apply continuous_pi
    intro j
    apply Continuous.subtype_mk
    exact (Circle.exp.continuous.comp (wave N c j).continuous).subtype_val
  source' := by
    funext j
    apply Subtype.ext
    change (Circle.exp (((0:ℝ) + skew N c j * tent 0)*turn N j) : ℂ) = 1
    simp [tent]
  target' := by
    funext j
    apply Subtype.ext
    change (Circle.exp (((1:ℝ) + skew N c j * tent 1)*turn N j) : ℂ) = _
    rw [show tent 1 = 0 by simp [tent],mul_zero,add_zero,one_mul,arrives]; rfl

theorem valid (N : ℕ) (c : ℝ) : chart (trip N c) (wave N c) := by
  constructor
  · intro j
    change ((0:ℝ) + skew N c j * tent 0)*turn N j = 0
    simp [tent]
  · intro j t
    rw [show point j originBank.val = 1 by apply Circle.ext; rfl,div_one]
    rfl

theorem ratio (N : ℕ) (c : ℝ) (j : ℕ) (t : unitInterval) :
    mismatch (trip N c t) j = Circle.exp
      (((t:ℝ)+skew N c j*tent t)*turn N j - 4*((t:ℝ)+skew N c (j+1)*tent t)*turn N (j+1)) := by
  change Circle.exp (wave N c j t) / (Circle.exp (wave N c (j+1) t))^4 = _
  rw [← Circle.exp_nsmul,← Circle.exp_sub,nsmul_eq_mul]
  push_cast
  rw [mul_assoc (4:ℝ)]
  rfl

theorem early (N : ℕ) (c : ℝ) (j : ℕ) (hj : j < N) (t : unitInterval) :
    mismatch (trip N c t) j = 1 := by
  rw [ratio,turnStep _ _ hj]
  unfold skew
  rw [max_eq_left hj.le,max_eq_left hj]
  ring_nf
  simp

theorem allowed (N : ℕ) (c : ℝ) : hidden (trip N c) N := by
  intro j t
  by_cases h : j < N
  · rw [linkValue,early N c j h,Circle.coe_one,sub_self,norm_zero,mul_zero]
    unfold amp; positivity
  · have m : amp j ≤ amp N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt h)
    have b := norm_sub_le (mismatch (trip N c t) j : ℂ) 1
    rw [Circle.norm_coe,norm_one] at b
    exact (mul_le_mul_of_nonneg_left b (DeepThought.EnergyTail.pos j).le).trans (by linarith)

theorem tail (N : ℕ) (c : ℝ) (j : ℕ) (hj : N ≤ j) (t : unitInterval) :
    mismatch (trip N c t) j = Circle.exp
      (-2*Real.pi*((t:ℝ)+c*amp j*tent t/3)) := by
  rw [ratio]
  unfold turn skew
  rw [Nat.sub_eq_zero_of_le hj,Nat.sub_eq_zero_of_le (by omega : N ≤ j+1),
    max_eq_right hj,max_eq_right (by omega : N ≤ j+1),
    show amp (j+1) = amp j/2 by unfold amp; rw [pow_succ]; ring]
  congr 1; ring

theorem half (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    Circle.exp (-2*Real.pi*u) = -1 ↔ u = 1/2 := by
  have neg : Circle.exp (-Real.pi) = -1 := by
    rw [Circle.exp_neg,show Circle.exp Real.pi = -1 by
      apply Circle.ext; rw [Circle.coe_exp,exp_pi_mul_I,Circle.coe_neg,Circle.coe_one]]
    simp
  constructor
  · intro h
    have p : 0 < u := by
      rcases hu.eq_or_lt with e|l
      · rw [← e,mul_zero] at h
        have b := congrArg (fun z : Circle => (z:ℂ)) h
        change (Circle.exp 0 : ℂ) = (↑(-1:Circle) : ℂ) at b
        rw [Circle.coe_exp,Circle.coe_neg,Circle.coe_one] at b
        norm_num at b
      · exact l
    have a : Circle.exp (-Real.pi - (-2*Real.pi*u)) = 1 := by rw [Circle.exp_sub,h,neg]; simp
    have e := congrArg (fun z : Circle => (z:ℂ)) a
    change (Circle.exp _ : ℂ) = (↑(1:Circle) : ℂ) at e
    rw [Circle.coe_exp,Circle.coe_one] at e
    have l := log_exp (x:=↑(-Real.pi - (-2*Real.pi*u))*I)
      (by simp; nlinarith [Real.pi_pos]) (by simp; nlinarith [Real.pi_pos])
    rw [e,log_one] at l
    have b := congrArg Complex.im l
    simp at b
    nlinarith [Real.pi_pos]
  · rintro rfl
    rwa [show -2*Real.pi*(1/2) = -Real.pi by ring]

theorem timing (N : ℕ) (c : ℝ) (hc : 0 < c) (cap : c ≤ 1)
    (j : ℕ) (hj : N ≤ j) (t : unitInterval) :
    mismatch (trip N c t) j = -1 ↔ (t:ℝ)*(1+c*amp j/3) = 1/2 := by
  have a := DeepThought.EnergyTail.pos j
  have b : c*amp j ≤ 1 := by
    have m : amp j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have ht := t.property
  have l : 0 ≤ tent t := le_min ht.1 (sub_nonneg.mpr ht.2)
  have u : tent t ≤ 1-(t:ℝ) := min_le_right _ _
  have z : 0 ≤ c*amp j*tent t := by positivity
  rw [tail N c j hj,half _ (by linarith [ht.1]) (by nlinarith [ht.2])]
  constructor
  · intro h
    have le : (t:ℝ) ≤ 1-t := by linarith
    rw [tent,min_eq_left le] at h
    linarith
  · intro h
    rw [tent,min_eq_left (by nlinarith [mul_nonneg ht.1 (mul_pos hc a).le] : (t:ℝ) ≤ 1-t)]
    linarith

theorem distinct (N : ℕ) (c : ℝ) (hc : 0 < c) (cap : c ≤ 1) (t : unitInterval) :
    Set.Subsingleton {j | mismatch (trip N c t) j = -1} := by
  have aux (j : ℕ) (h : mismatch (trip N c t) j = -1) :
      (t:ℝ)*(1+c*amp j/3) = 1/2 := by
    by_cases hj : N ≤ j
    · exact (timing N c hc cap j hj t).mp h
    rw [early N c j (by omega)] at h
    have e := congrArg (fun z : Circle => (z:ℂ)) h
    change (↑(1:Circle) : ℂ) = (↑(-1:Circle) : ℂ) at e
    rw [Circle.coe_neg,Circle.coe_one] at e
    norm_num at e
  intro i hi j hj
  have a := aux i hi
  have b := aux j hj
  have nz : (t:ℝ) ≠ 0 := by intro h; rw [h,zero_mul] at a; norm_num at a
  have e := mul_left_cancel₀ nz (a.trans b.symm)
  have eq : amp i = amp j := mul_left_cancel₀ hc.ne' (by linarith : c*amp i = c*amp j)
  have strict : StrictAnti amp := by
    apply strictAnti_nat_of_succ_lt
    intro k
    rw [show amp (k+1) = amp k/2 by unfold amp; rw [pow_succ]; ring]
    linarith [DeepThought.EnergyTail.pos k]
  exact strict.injective eq

theorem interval (a v : ℝ) (s t : unitInterval) (h : s ≤ t) :
    (((t:ℝ)+a*tent t)*v - ((s:ℝ)+a*tent s)*v)^2 / ((t:ℝ)-s) ≤
    (((t:ℝ)-s)*(1+a^2) + 2*a*(tent t - tent s))*v^2 := by
  rcases h.eq_or_lt with rfl|l
  · simp
  have u : 0 < (t:ℝ)-s := sub_pos.mpr l
  have q : |tent t - tent s| ≤ (t:ℝ)-s := by
    unfold tent
    apply abs_le.mpr
    constructor <;> simp only [min_def] <;> split_ifs <;> linarith
  have r := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at r
  apply (div_le_iff₀ u).mpr
  nlinarith only [mul_nonneg (sq_nonneg (a*v)) (sub_nonneg.mpr r)]

theorem waveBill (N : ℕ) (c : ℝ) (t : ℕ → unitInterval) (n : ℕ) (ht : Monotone t)
    (h0 : t 0 = 0) (hn : t n = 1) (j : ℕ) :
    bill (wave N c) t n j ≤ (1+(skew N c j)^2)*(turn N j)^2 := by
  unfold bill
  apply (Finset.sum_le_sum (s:=Finset.range n) (fun i _ =>
    interval (skew N c j) (turn N j) _ _ (ht (Nat.le_succ i)))).trans
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,
    Finset.sum_range_sub (fun i => (t i:ℝ)),Finset.sum_range_sub (fun i => tent (t i)),h0,hn]
  simp [tent]

theorem exactBill (N : ℕ) (c : ℝ) (j : ℕ) :
    bill (wave N c) grid 2 j = (1+(skew N c j)^2)*(turn N j)^2 := by
  rw [splitBill _ _ (valid N c)]
  change (((1:ℝ)+skew N c j*tent 1)*turn N j)^2 +
    (2*((1/2+skew N c j*tent mid)*turn N j)- (1+skew N c j*tent 1)*turn N j)^2 = _
  rw [show tent 1 = 0 by simp [tent],show tent mid = 1/2 by norm_num [tent,mid]]
  ring

theorem lowCost (N : ℕ) (c : ℝ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (sw : Summable w) :
    capped w (wave N c) ((1+c^2) * ∑' j, price w N j) := by
  intro t n ht h0 hn F
  have b := Summable.sum_le_tsum F (fun j _ => mul_nonneg (hw j) (sq_nonneg (turn N j)))
    (finitePrice w hw sw N)
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 1+c^2))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have m : amp (max N j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have a : (skew N c j)^2 ≤ c^2 := by
    rw [skew,mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (DeepThought.EnergyTail.pos _).le m)
  rw [mul_left_comm (1+c^2)]
  apply mul_le_mul_of_nonneg_left _ (hw j)
  exact (waveBill N c t n ht h0 hn j).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

theorem nearOptimal (N : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (sw : Summable w)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (p : Trip) (f : Angles), hidden p N ∧ chart p f ∧
      capped w f ((1+ε) * ∑' j, price w N j) ∧
      ∀ t, Set.Subsingleton {j | mismatch (p t) j = -1} := by
  let c := min ε 1
  have hc : 0 < c := lt_min he zero_lt_one
  have cap : c ≤ 1 := min_le_right _ _
  refine ⟨trip N c,wave N c,allowed N c,valid N c,?_,distinct N c hc cap⟩
  intro t n ht h0 hn F
  apply (lowCost N c w hw sw t n ht h0 hn F).trans
  apply mul_le_mul_of_nonneg_right _ (tsum_nonneg (fun j => mul_nonneg (hw j) (sq_nonneg _)))
  nlinarith [show c ≤ ε from min_le_left _ _]

def crossing (c : ℝ) (j : ℕ) := 1/2 / (1+c*amp j/3)

theorem crosses (N : ℕ) (c : ℝ) (hc : 0 < c) (cap : c ≤ 1)
    (j : ℕ) (hj : N ≤ j) :
    ∃ t : unitInterval, (t:ℝ) = crossing c j ∧ mismatch (trip N c t) j = -1 := by
  have a := DeepThought.EnergyTail.pos j
  have b : 0 < 1+c*amp j/3 := by positivity
  have e : crossing c j ∈ Set.Icc (0:ℝ) 1 := by
    unfold crossing
    exact ⟨by positivity,(div_le_iff₀ b).mpr (by nlinarith)⟩
  refine ⟨⟨_,e⟩,rfl,(timing N c hc cap j hj _).mpr ?_⟩
  exact div_mul_cancel₀ _ b.ne'

open Filter Topology in
theorem clustering (c : ℝ) : Tendsto (crossing c) atTop (𝓝 (1/2)) := by
  have a : Tendsto amp atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have b := ((a.const_mul c).div_const 3).const_add 1
  have d : Tendsto (fun j => 1+c*amp j/3) atTop (𝓝 1) := by simpa using b
  have e := (tendsto_const_nhds (x:=(1/2:ℝ))).div d one_ne_zero
  rw [div_one] at e
  exact e

theorem stability (N : ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (sw : Summable w)
    (p : Trip) (f : Angles) (hp : hidden p N) (hf : chart p f) (δ : ℝ)
    (cap : capped w f ((∑' j, price w N j) + δ)) :
    (∑' j, w j * (2*f j mid - f j 1)^2) ≤ δ := by
  have mono : Monotone grid := by
    apply monotone_nat_of_le_succ
    rintro (_|(_|i))
    · exact show (0:unitInterval) ≤ mid from mid.property.1
    · exact show mid ≤ (1:unitInterval) from mid.property.2
    · exact le_rfl
  let extra := fun j => w j * (2*f j mid - f j 1)^2
  let full := fun j => price w N j + extra j
  have nonneg : 0 ≤ full := fun j =>
    add_nonneg (mul_nonneg (hw j) (sq_nonneg _)) (mul_nonneg (hw j) (sq_nonneg _))
  have bound (F : Finset ℕ) : ∑ j ∈ F, full j ≤ (∑' j, price w N j) + δ := by
    apply le_trans _ (cap grid 2 mono rfl rfl F)
    apply Finset.sum_le_sum
    intro j _
    rw [splitBill p f hf,mul_add]
    have h := pow_le_pow_left₀ (by unfold turn; positivity) (leastTurn p N hp f hf j) 2
    rw [sq_abs] at h
    exact add_le_add (mul_le_mul_of_nonneg_left h (hw j)) le_rfl
  have a := finitePrice w hw sw N
  have e : Summable extra := Summable.of_nonneg_of_le
    (fun j => mul_nonneg (hw j) (sq_nonneg _))
    (fun j => le_add_of_nonneg_left (mul_nonneg (hw j) (sq_nonneg _)))
    (summable_of_sum_le nonneg bound)
  have b := Real.tsum_le_of_sum_le nonneg bound
  unfold full at b
  rw [a.tsum_add e] at b
  exact le_of_add_le_add_left b

end
end DeepThought.StaggeredAction
