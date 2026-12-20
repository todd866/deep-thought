import PhaseSlips

namespace DeepThought.SlipSpeed
open Complex Filter Topology DeepThought.SparseEar DeepThought.ClockOrbit DeepThought.ClockWords
open DeepThought.ClockPaths DeepThought.PhaseSlips DeepThought.EnergyTail
noncomputable section
variable {x y : X}

def linkValue (p : Path x.val y.val) (j : ℕ) (t : unitInterval) : ℂ :=
  mismatch (p t) j

def commonPace (p : Path x.val y.val) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ j t u, dist t u < δ →
    ‖linkValue p j t - linkValue p j u‖ < ε

/-- One accumulation time works for every tolerance. For each tolerance,
the same unbounded set of links stays near opposition across a whole window. -/
theorem crowd (p : Path x.val y.val) (different : ¬ Joined x y) (pace : commonPace p) :
    ∃ a : unitInterval, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
      ∀ N : ℕ, ∃ j ≥ N, ∀ u, dist u a < r → ‖linkValue p j u - (-1)‖ < ε := by
  choose j hj t ht using fun N => unavoidable p different N
  obtain ⟨a,φ,mono,lim⟩ := CompactSpace.tendsto_subseq t
  refine ⟨a,fun ε he => ?_⟩
  obtain ⟨δ,hd,h⟩ := pace ε he
  refine ⟨δ/2,by positivity,fun N => ?_⟩
  obtain ⟨n,hn,near⟩ := ((eventually_ge_atTop N).and
    (Metric.tendsto_nhds.mp lim (δ/2) (by positivity))).exists
  refine ⟨j (φ n),hn.trans ((mono.id_le n).trans (hj _)),fun u hu => ?_⟩
  have d : dist u (t (φ n)) < δ := by
    change dist (t (φ n)) a < δ/2 at near
    linarith [dist_triangle u a (t (φ n)),dist_comm a (t (φ n))]
  have e : linkValue p (j (φ n)) (t (φ n)) = -1 := by
    rw [linkValue,ht,Circle.coe_neg,Circle.coe_one]
  rw [← e]
  exact h _ _ _ d

theorem sparseBarrier (p : Path x.val y.val) (pace : commonPace p)
    (sparse : ∀ t, ∃ N : ℕ, ∀ j ≥ N, ‖linkValue p j t - 1‖ ≤ 1) : Joined x y := by
  by_contra diff
  obtain ⟨a,h⟩ := crowd p diff pace
  obtain ⟨r,hr,all⟩ := h 1 zero_lt_one
  obtain ⟨N,hN⟩ := sparse a
  obtain ⟨j,hj,u⟩ := all N
  have e := u a (by simpa using hr)
  have d := norm_sub_le (linkValue p j a - (-1)) (linkValue p j a - 1)
  rw [show (linkValue p j a - (-1)) - (linkValue p j a - 1) = 2 by ring,Complex.norm_ofNat] at d
  linarith [hN j hj]

theorem serialCost (different : ¬ Joined x y) (N : ℕ) : ¬ commonPace (route x y N) := by
  intro pace
  apply different
  apply sparseBarrier _ pace
  intro t
  by_cases h : ∃ j, mismatch (route x y N t) j ≠ 1
  · obtain ⟨i,hi⟩ := h
    refine ⟨i+1,fun j hj => ?_⟩
    have e : mismatch (route x y N t) j = 1 := by
      by_contra bad
      have eq : i = j := serial x y N t hi bad
      omega
    simp [linkValue,e]
  · push Not at h
    exact ⟨0,fun j _ => by simp [linkValue,h]⟩

theorem clip (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a-b| := by
  rw [max_comm,max_comm 0 (min 1 b)]
  apply (abs_max_sub_max_le_abs _ _ _).trans
  rcases le_total 1 a with h|h <;> rcases le_total 1 b with g|g
  · rw [min_eq_left h,min_eq_left g,sub_self,abs_zero]; exact abs_nonneg _
  · rw [min_eq_left h,min_eq_right g,abs_of_nonneg (by linarith : 0 ≤ 1-b)]
    linarith [le_abs_self (a-b)]
  · rw [min_eq_right h,min_eq_left g,abs_of_nonpos (by linarith : a-1 ≤ 0)]
    linarith [neg_le_abs (a-b)]
  · rw [min_eq_right h,min_eq_right g]

theorem rampRate (j : ℕ) (t u : unitInterval) :
    amp j * |ramp (j+1) t - ramp (j+1) u| ≤ 4*dist t u := by
  unfold ramp
  apply (mul_le_mul_of_nonneg_left (clip _ _) (DeepThought.EnergyTail.pos j).le).trans
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,
    abs_of_pos (sub_pos.mpr (PhaseSlips.ordered (Nat.lt_succ_self _)))]
  have e : cut (j+1+1) - cut (j+1) = amp j / 4 := by
    unfold amp cut; rw [pow_succ,pow_succ]; ring
  rw [e,Subtype.dist_eq,Real.dist_eq]
  have nz := (DeepThought.EnergyTail.pos j).ne'
  exact le_of_eq (by field_simp)

theorem alignBound (x : X) (j : ℕ) : |align x.val j| ≤ 4^j := by
  unfold align
  rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (show (0:ℝ) < 4^j by positivity)]
  apply (div_le_iff₀ Real.pi_pos).mpr
  rw [mul_comm _ Real.pi]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨(neg_pi_lt_arg _).le,arg_le_pi _⟩)
    (by positivity)

def jump (x y : X) (N j : ℕ) := schedule x y N j - schedule x y N (j+1)

theorem jumpBound (x y : X) (N j : ℕ) : |jump x y N j| ≤ 10*4^j := by
  unfold jump schedule
  by_cases h : j < N
  · rw [max_eq_left h.le,max_eq_left h,sub_self,abs_zero]; positivity
  · have a := le_of_not_gt h
    rw [max_eq_right a,max_eq_right (by omega : N ≤ j+1)]
    have b (q : X) := abs_le.mp (alignBound q j)
    have c (q : X) := abs_le.mp (alignBound q (j+1))
    simp only [pow_succ] at c
    apply abs_le.mpr
    constructor <;> linarith [b x,b y,c x,c y]

theorem formula (x y : X) (N j : ℕ) (t : unitInterval) :
    linkValue (route x y N) j t = tone (ramp (j+1) t * jump x y N j) j := by
  let s := schedule x y N
  rw [linkValue,mismatch,Circle.coe_div,Circle.coe_pow]
  change (tone (clock s j t) j * (x.val j).val) /
    (tone (clock s (j+1) t) (j+1) * (x.val (j+1)).val)^4 = _
  rw [mul_pow,← ClockOrbit.chain,← x.property j]
  have nz : (x.val j).val ≠ 0 := norm_ne_zero_iff.mp (by rw [(x.val j).property]; norm_num)
  have nt : tone (clock s (j+1) t) j ≠ 0 := exp_ne_zero _
  apply (div_eq_iff (mul_ne_zero nt nz)).mpr
  rw [← mul_assoc,← addTone]
  have e : ramp (j+1) t * jump x y N j + clock s (j+1) t = clock s j t := by
    change ramp (j+1) t * (s j - s (j+1)) + clock s (j+1) t = _
    rw [clock]; ring
  rw [e]

theorem variation (j : ℕ) (a b v : ℝ) (hv : |v| ≤ 10*4^j) :
    ‖tone (a*v) j - tone (b*v) j‖ ≤ 40*|a-b| := by
  have e : tone (a*v) j - tone (b*v) j = (tone ((a-b)*v) j - 1)*tone (b*v) j := by
    rw [sub_mul (tone _ _) 1,← addTone,one_mul,show (a-b)*v+b*v=a*v by ring]
  rw [e,norm_mul,show ‖tone (b*v) j‖ = 1 by rw [tone,norm_exp_ofReal_mul_I],mul_one]
  apply (chord _).trans
  rw [abs_div,abs_mul,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : 0 < (4:ℝ)^j)]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ 4*(|a-b| * (10*4^j)) := mul_le_mul Real.pi_lt_four.le
      (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) (by positivity) (by norm_num)
    _ = _ := by ring

theorem weightedRate (x y : X) (N j : ℕ) (t u : unitInterval) :
    amp j * ‖linkValue (route x y N) j t - linkValue (route x y N) j u‖ ≤ 160*dist t u := by
  rw [formula,formula]
  apply (mul_le_mul_of_nonneg_left (variation j _ _ _ (jumpBound x y N j))
    (DeepThought.EnergyTail.pos j).le).trans
  linarith [rampRate j t u]

theorem divergent (p : Path x.val y.val) (different : ¬ Joined x y) (pace : commonPace p) :
    ∃ a : unitInterval, ∃ r : ℝ, 0 < r ∧ ∀ t, dist t a < r →
      ¬ Summable (fun j => ‖linkValue p j t - 1‖^2) := by
  obtain ⟨a,h⟩ := crowd p different pace
  obtain ⟨r,hr,all⟩ := h 1 zero_lt_one
  refine ⟨a,r,hr,fun t ht finite => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (finite.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  obtain ⟨j,hj,h⟩ := all N
  have e := h t ht
  have d := norm_sub_le (linkValue p j t - (-1)) (linkValue p j t - 1)
  rw [show (linkValue p j t - (-1)) - (linkValue p j t - 1) = 2 by ring,Complex.norm_ofNat] at d
  have l : 1 < ‖linkValue p j t - 1‖ := by linarith
  nlinarith [hN j hj]

theorem support (x y : X) (N : ℕ) (t : unitInterval) :
    ∃ i : ℕ, ∀ j, j ≠ i → linkValue (route x y N) j t = 1 := by
  by_cases h : ∃ i, mismatch (route x y N t) i ≠ 1
  · obtain ⟨i,hi⟩ := h
    refine ⟨i,fun j ne => ?_⟩
    have e : mismatch (route x y N t) j = 1 := by
      by_contra bad
      exact ne (serial x y N t bad hi)
    rw [linkValue,e,Circle.coe_one]
  · push Not at h
    exact ⟨0,fun j _ => by rw [linkValue,h,Circle.coe_one]⟩

theorem totalRate (x y : X) (N : ℕ) (t u : unitInterval) :
    (∑' j, amp j * ‖linkValue (route x y N) j t - linkValue (route x y N) j u‖)
      ≤ 320*dist t u := by
  obtain ⟨i,hi⟩ := support x y N t
  obtain ⟨k,hk⟩ := support x y N u
  rw [tsum_eq_sum (s:={i,k})]
  · apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => weightedRate x y N j t u)).trans
    have p : ({i,k} : Finset ℕ).card ≤ 2 := by
      by_cases h : i = k <;> simp [h]
    rw [nsmul_eq_mul]
    have b : ((({i,k} : Finset ℕ).card):ℝ) ≤ 2 := by exact_mod_cast p
    nlinarith [dist_nonneg (x:=t) (y:=u)]
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    rw [hi j hj.1,hk j hj.2,sub_self,norm_zero,mul_zero]

end
end DeepThought.SlipSpeed
