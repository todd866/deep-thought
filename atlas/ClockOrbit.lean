import FiniteBits

namespace DeepThought.ClockOrbit
open Complex Filter Topology DeepThought.SparseEar DeepThought.CollectiveRead
open DeepThought.ClockPrecision (Phases)
open DeepThought.FiniteBits DeepThought.EnergyTail
noncomputable section

def coherent (q : Phases ℕ) := ∀ j, (q j).val = (q (j+1)).val ^ 4
def localClock (q : Phases ℕ) := ∀ N : ℕ, ∃ t : ℝ, ∀ j ≤ N, tone t j = (q j).val
def globalClock (q : Phases ℕ) := ∃ t : ℝ, ∀ j, tone t j = (q j).val
def tailOne (q : Phases ℕ) := Tendsto (fun j => (q j).val) atTop (𝓝 1)
def align (q : Phases ℕ) (N : ℕ) : ℝ := (q N).val.arg * 4^N / Real.pi

theorem chain (t : ℝ) (j : ℕ) : tone t j = tone t (j+1)^4 := by
  unfold tone
  rw [← exp_nat_mul,pow_succ]
  congr 1
  push_cast
  ring

theorem atIndex (q : Phases ℕ) (N : ℕ) : tone (align q N) N = (q N).val := by
  rw [tone,align,show Real.pi * ((q N).val.arg * 4^N / Real.pi) / 4^N = (q N).val.arg by
    field_simp [Real.pi_ne_zero]]
  simpa only [(q N).property,ofReal_one,one_mul] using norm_mul_exp_arg_mul_I (q N).val

theorem prefixMatch (q : Phases ℕ) (h : coherent q) (N j : ℕ) (hj : j ≤ N) :
    tone (align q N) j = (q j).val := by
  induction hj using Nat.decreasingInduction with
  | self => exact atIndex q N
  | of_succ k _ ih => rw [chain,ih,← h k]

theorem finiteCriterion (q : Phases ℕ) : localClock q ↔ coherent q := by
  constructor
  · intro hl j
    obtain ⟨t,ht⟩ := hl (j+1)
    rw [← ht j (by omega),← ht (j+1) le_rfl,chain]
  · exact fun h N => ⟨align q N,prefixMatch q h N⟩

theorem slow (t : ℝ) : Tendsto (tone t) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have l : Tendsto (fun j : ℕ => Real.pi*t/4^j) atTop (𝓝 0) := by
    simpa [div_pow,div_eq_mul_inv] using h.const_mul (Real.pi*t)
  let f : ℝ → ℂ := fun x => exp (↑x * I)
  have c : Continuous f := by unfold f; fun_prop
  have u : Tendsto (fun j : ℕ => f (Real.pi*t/4^j)) atTop (𝓝 (f 0)) :=
    (c.tendsto 0).comp l
  rw [show f 0 = 1 by simp [f]] at u
  exact u

theorem unwrap (q : Phases ℕ) (h : coherent q) (u : tailOne q) :
    ∀ᶠ j in atTop, align q j = align q (j+1) := by
  have a : Tendsto (fun j => 4*(q j).val.arg) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuousAt_arg one_mem_slitPlane).tendsto.comp u).const_mul (4:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((a.eventually (lt_mem_nhds
    (neg_neg_of_pos Real.pi_pos))).and (a.eventually (gt_mem_nhds Real.pi_pos)))
  filter_upwards [eventually_ge_atTop N] with j hj
  obtain ⟨l,r⟩ := hN (j+1) (by omega)
  have nz : (q (j+1)).val ≠ 0 := norm_ne_zero_iff.mp (by rw [(q (j+1)).property]; norm_num)
  have e : log (q j).val = 4*log (q (j+1)).val := by
    rw [h j,← exp_log nz,← exp_nat_mul,exp_log nz]
    push_cast
    apply log_exp
    · simpa [mul_im,log_im] using l
    · simpa [mul_im,log_im] using r.le
  have b := congrArg Complex.im e
  simp [mul_im,log_im] at b
  unfold align
  rw [b,pow_succ]; ring

theorem exactCriterion (q : Phases ℕ) : globalClock q ↔ localClock q ∧ tailOne q := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨fun _ => ⟨t,fun j _ => h j⟩,?_⟩
    unfold tailOne
    simpa only [← h] using slow t
  · rintro ⟨localH,u⟩
    have h := (finiteCriterion q).mp localH
    obtain ⟨N,hN⟩ := eventually_atTop.1 (unwrap q h u)
    refine ⟨align q N,fun j => ?_⟩
    rcases le_total j N with hj|hj
    · exact prefixMatch q h N j hj
    · have same : align q N = align q j := by
        induction j, hj using Nat.le_induction with
        | base => rfl
        | succ k hk ih => exact ih.trans (hN k hk)
      rw [same,atIndex]

def third : Phases ℕ := fun _ => ⟨tone (2/3) 0, by rw [tone,norm_exp_ofReal_mul_I]⟩

theorem thirdExample : localClock third ∧ ¬ globalClock third := by
  have u : tone (2/3) 0 ^ 3 = 1 := by
    rw [tone,← exp_nat_mul]
    convert exp_two_pi_mul_I using 2
    push_cast
    ring
  constructor
  · apply (finiteCriterion _).mpr
    intro j
    change tone (2/3) 0 = tone (2/3) 0 ^ 4
    rw [show (4:ℕ) = 3+1 by rfl,pow_succ,u,one_mul]
  · intro g
    have a := ((exactCriterion _).mp g).2
    have eq : tone (2/3) 0 = 1 := tendsto_nhds_unique
      (tendsto_const_nhds (x := tone (2/3) 0) (f := atTop (α:=ℕ))) a
    have m := congrArg Complex.im eq
    rw [tone,exp_ofReal_mul_I_im,one_im,pow_zero,div_one] at m
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < Real.pi*(2/3))
      (by linarith [Real.pi_pos])).ne m.symm

def zeroPhase : Phases ℕ := fun _ => ⟨1,norm_one⟩
def orbit (s : ℝ) : Phases ℕ := fun j => ⟨tone s j,by rw [tone,norm_exp_ofReal_mul_I]⟩

theorem translate (s t : ℝ) : value zeroPhase 0 (s+t) = value (orbit s) 0 t := by
  unfold value hear
  apply congrArg (fun x : ℂ => x.re + 0)
  apply tsum_congr
  intro j
  have e : tone (s+t) j = tone s j * tone t j := by
    rw [tone,mul_add,add_div,ofReal_add,add_mul,exp_add]; rfl
  simp [e,coeff,zeroPhase,orbit,mul_assoc]

theorem traceCriterion (q : Phases ℕ) :
    (∃ s, ∀ t, value zeroPhase 0 (s+t) = value q 0 t) ↔ globalClock q := by
  constructor
  · rintro ⟨s,h⟩
    have u : RealRead.reading (coeff (orbit s)) 0 = RealRead.reading (coeff q) 0 := by
      funext k
      have e := h (2^k/2)
      rw [translate] at e
      exact e
    have a := (RealRead.doubling _ _ (finiteSignal _) (finiteSignal _) _ _ u).1
    refine ⟨s,fun j => ?_⟩
    have e := congrFun a j
    simp only [coeff,orbit] at e
    exact mul_left_cancel₀ (ofReal_ne_zero.mpr (DeepThought.EnergyTail.pos j).ne') e
  · rintro ⟨s,h⟩
    have e : orbit s = q := funext fun j => Subtype.ext (h j)
    exact ⟨s,fun t => by rw [translate,e]⟩

theorem prefixTrace (q : Phases ℕ) (N : ℕ) (s : ℝ) (hs : ∀ j ≤ N, tone s j = (q j).val)
    (t : ℝ) : |value zeroPhase 0 (s+t) - value q 0 t| ≤ 4*amp N := by
  rw [translate]
  let f := fun j => coeff (orbit s) j * tone t j - coeff q j * tone t j
  have u : HasSum f (hear (coeff (orbit s)) t - hear (coeff q) t) :=
    (audible _ (finiteSignal _) _).hasSum.sub (audible _ (finiteSignal _) _).hasSum
  have ht := (summable_nat_add_iff (f:=f) N).mpr u.summable
  have p : (∑ j ∈ Finset.range N, f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [f,coeff,orbit,hs j (Finset.mem_range.mp hj).le]
  have e := ht.hasSum.sum_range_add.unique u
  rw [p,zero_add] at e
  unfold value
  rw [add_zero,add_zero,← sub_re,← e]
  apply (abs_re_le_norm _).trans
  have g := (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
    (2*amp N)
  rw [show 4*amp N = 2*amp N*(1-1/2)⁻¹ by ring]
  apply ht.hasSum.norm_le_of_bounded g
  intro j
  unfold f
  apply (norm_sub_le _ _).trans
  simp only [norm_mul,size,tone,norm_exp_ofReal_mul_I,mul_one,amp,pow_add]
  exact le_of_eq (by ring)

theorem uniformTrace (q : Phases ℕ) (h : localClock q) (N : ℕ) :
    ∃ s, ∀ t, |value zeroPhase 0 (s+t) - value q 0 t| ≤ 4*amp N := by
  obtain ⟨s,hs⟩ := h N
  refine ⟨s,fun t => ?_⟩
  exact prefixTrace q N s hs t

def approximable (q : Phases ℕ) :=
  ∀ N : ℕ, ∃ s, ∀ t, |value zeroPhase 0 (s+t) - value q 0 t| ≤ 4*amp N

theorem limitCoherent (q : Phases ℕ) (s : ℕ → ℝ)
    (bound : ∀ j, ∀ᶠ N in atTop, ‖coeff (orbit (s N)) j - coeff q j‖ ≤ 30*(2*amp N)) :
    coherent q := by
  have conv (j : ℕ) : Tendsto (fun N => tone (s N) j) atTop (𝓝 (q j).val) := by
    have l : Tendsto (fun N => 30*(2*amp N)) atTop (𝓝 (0:ℝ)) := by
      have g := tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      simpa only [mul_zero,amp] using (g.const_mul (2:ℝ)).const_mul (30:ℝ)
    have t : Tendsto (fun N => coeff (orbit (s N)) j) atTop (𝓝 (coeff q j)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (bound j) l
    have nz : (amp j : ℂ) ≠ 0 := ofReal_ne_zero.mpr (DeepThought.EnergyTail.pos j).ne'
    simpa [coeff,orbit,nz] using t.div_const (amp j : ℂ)
  intro j
  apply tendsto_nhds_unique (conv j)
  exact ((conv (j+1)).pow 4).congr' (Eventually.of_forall fun n => (chain (s n) j).symm)

theorem closureCriterion (q : Phases ℕ) : approximable q ↔ coherent q := by
  constructor
  · intro h
    choose s hs using h
    apply limitCoherent q s
    intro j
    filter_upwards with N
    apply radius _ _ 0 0 _ N (by linarith [DeepThought.EnergyTail.pos N]) _ j
    intro t _
    have a := hs N t
    rw [translate] at a
    linarith
  · exact fun h => uniformTrace q ((finiteCriterion q).mpr h)

theorem strictGap : approximable third ∧ ¬ ∃ s, ∀ t, value zeroPhase 0 (s+t) = value third 0 t :=
  ⟨uniformTrace third thirdExample.1,mt (traceCriterion third).mp thirdExample.2⟩

end
end DeepThought.ClockOrbit
