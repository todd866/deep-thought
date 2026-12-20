import ClockOrbit

namespace DeepThought.ClockBudget
open Complex Filter Topology DeepThought.SparseEar DeepThought.CollectiveRead
open DeepThought.ClockPrecision (Phases)
open DeepThought.FiniteBits DeepThought.EnergyTail DeepThought.ClockOrbit
noncomputable section

theorem upper (q : Phases ℕ) (h : coherent q) (N : ℕ) :
    ∃ s : ℝ, |s| ≤ 4^N ∧ ∀ t, |value zeroPhase 0 (s+t) - value q 0 t| ≤ 4*amp N := by
  refine ⟨align q N,?_,prefixTrace q N _ (prefixMatch q h N)⟩
  unfold align
  rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (show (0:ℝ) < 4^N by positivity)]
  apply (div_le_iff₀ Real.pi_pos).mpr
  rw [mul_comm _ Real.pi]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨(neg_pi_lt_arg _).le,arg_le_pi _⟩)
    (by positivity)

theorem shrink (z : ℂ) (hz : ‖z‖ = 1) (h : ‖z-1‖ ≤ 1/4) :
    ‖z-1‖ ≤ 1/2 * ‖z^4-1‖ := by
  have u : 3/2 ≤ ‖z+1‖ := by
    have a := norm_sub_le (z+1) (z-1)
    rw [show z+1-(z-1) = 2 by ring,Complex.norm_ofNat] at a
    linarith
  have b : ‖z^2-1‖ ≤ 1/2 := by
    rw [show z^2-1 = (z-1)*(z+1) by ring,norm_mul]
    have e := norm_add_le z 1
    rw [hz,norm_one] at e
    nlinarith [norm_nonneg (z-1)]
  have v : 3/2 ≤ ‖z^2+1‖ := by
    have a := norm_sub_le (z^2+1) (z^2-1)
    rw [show z^2+1-(z^2-1) = 2 by ring,Complex.norm_ofNat] at a
    linarith
  rw [show z^4-1 = (z-1)*((z+1)*(z^2+1)) by ring,norm_mul,norm_mul]
  have p : 2 ≤ ‖z+1‖ * ‖z^2+1‖ := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left p (norm_nonneg (z-1))]

theorem rigidity (q : Phases ℕ) (h : coherent q)
    (small : ∀ᶠ j in atTop, ‖(q j).val-1‖ ≤ 1/4) : globalClock q := by
  apply (exactCriterion q).mpr
  refine ⟨(finiteCriterion q).mpr h,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 small
  have bound (k : ℕ) : ‖(q (k+N)).val-1‖ ≤ amp k := by
    induction k with
    | zero => simp only [zero_add,amp,pow_zero]; linarith [hN N le_rfl]
    | succ k ih =>
      rw [show k+1+N = k+N+1 by omega]
      have r := shrink _ (q (k+N+1)).property (hN _ (by omega))
      rw [← h (k+N)] at r
      rw [show amp (k+1) = 1/2 * amp k by unfold amp; rw [pow_succ]; ring]
      linarith
  unfold tailOne
  rw [← tendsto_add_atTop_iff_nat N]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) bound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))

def withinBudget (q : Phases ℕ) (N : ℕ) (s : ℝ) :=
  ∀ t, target (N+12) t → |value zeroPhase 0 (s+t) - value q 0 t| ≤ 2*amp (N+12)

def passes (q : Phases ℕ) (N : ℕ) := ∃ s : ℝ, |s| ≤ 4^N ∧ withinBudget q N s

theorem control {q : Phases ℕ} {N : ℕ} {s : ℝ} (h : withinBudget q N s) (j : ℕ) :
    ‖coeff (orbit s) j - coeff q j‖ ≤ 30*amp (N+12) := by
  apply radius _ _ 0 0 _ (N+12) le_rfl _ j
  intro t ht
  have a := h t ht
  rw [translate] at a
  exact a

theorem slowMode (q : Phases ℕ) (N : ℕ) (h : passes q N) :
    ‖(q (N+3)).val - 1‖ ≤ 1/4 := by
  obtain ⟨s,hs,m⟩ := h
  have p : ‖tone s (N+3) - 1‖ ≤ 1/16 := by
    apply (chord _).trans
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : (0:ℝ) < 4^(N+3))]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [pow_add]
    linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg s)]
  have a := control m (N+3)
  simp only [coeff,orbit,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (DeepThought.EnergyTail.pos _)] at a
  have scale : amp (N+12) = amp (N+3) / 512 := by
    change amp (N+3+9) = _
    unfold amp; rw [pow_add]; ring
  have b : ‖tone s (N+3) - (q (N+3)).val‖ ≤ 1/8 := by
    apply le_of_mul_le_mul_left _ (DeepThought.EnergyTail.pos (N+3))
    linarith [DeepThought.EnergyTail.pos (N+3)]
  have r := norm_sub_le (tone s (N+3)-1) (tone s (N+3)-(q (N+3)).val)
  rw [show tone s (N+3)-1-(tone s (N+3)-(q (N+3)).val) = (q (N+3)).val-1 by ring] at r
  linarith

theorem criterion (q : Phases ℕ) : globalClock q ↔ ∀ᶠ N in atTop, passes q N := by
  constructor
  · intro g
    obtain ⟨s,h⟩ := (traceCriterion q).mpr g
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4)).eventually
      (eventually_ge_atTop |s|)] with N hn
    refine ⟨s,hn,fun t _ => ?_⟩
    rw [h,sub_self,abs_zero]; unfold amp; positivity
  · intro h
    obtain ⟨K,hK⟩ := eventually_atTop.1 h
    have u (N : ℕ) : ∃ s : ℝ, K ≤ N → withinBudget q N s := by
      by_cases hn : K ≤ N
      · obtain ⟨s,_,m⟩ := hK N hn
        exact ⟨s,fun _ => m⟩
      · exact ⟨0,fun a => False.elim (hn a)⟩
    choose s hs using u
    have c : coherent q := by
      apply limitCoherent q s
      intro j
      filter_upwards [eventually_ge_atTop K] with N hn
      have b : amp (N+12) ≤ amp N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [control (hs N hn) j,DeepThought.EnergyTail.pos N]
    apply rigidity q c
    filter_upwards [eventually_ge_atTop (K+3)] with j hj
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
    rw [hn,add_comm]
    exact slowMode q n (hK n (by omega))

theorem thirdFails (N : ℕ) : ¬ passes third N := by
  intro h
  have p := slowMode third N h
  exact thirdExample.2 (rigidity third ((finiteCriterion third).mp thirdExample.1)
    (Eventually.of_forall fun _ => p))

/-- Translating the third-turn configuration hides the mismatch beyond any
chosen finite test budget while preserving its failure of exact alignment. -/
theorem delayed (K : ℕ) :
    ∃ q : Phases ℕ, coherent q ∧ ¬globalClock q ∧ ∀ N ≤ K, passes q N := by
  obtain ⟨s,hs⟩ := thirdExample.1 (K+13)
  have unit (j : ℕ) : ‖tone s j‖ = 1 := by rw [tone,norm_exp_ofReal_mul_I]
  have nz (j : ℕ) : tone s j ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
  let q : Phases ℕ := fun j => ⟨(third j).val / tone s j,by rw [norm_div,(third j).property,unit,div_one]⟩
  refine ⟨q,?_,?_,?_⟩
  · intro j
    change (third j).val / tone s j = ((third (j+1)).val / tone s (j+1))^4
    rw [div_pow,← chain,← ((finiteCriterion third).mp thirdExample.1) j]
  · rintro ⟨t,ht⟩
    apply thirdExample.2
    refine ⟨t+s,fun j => ?_⟩
    have pair : tone (t+s) j = tone t j * tone s j := by
      rw [tone,mul_add,add_div,ofReal_add,add_mul,exp_add]; rfl
    rw [pair,ht]
    exact div_mul_cancel₀ _ (nz j)
  · intro N hN
    refine ⟨0,by rw [abs_zero]; positivity,fun t _ => ?_⟩
    have a (j : ℕ) (hj : j ≤ K+13) : tone 0 j = (q j).val := by
      change tone 0 j = (third j).val / tone s j
      rw [← hs j hj,div_self (nz j)]
      simp [tone]
    apply (prefixTrace q (K+13) 0 a t).trans
    have b : amp (K+12) ≤ amp (N+12) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [show amp (K+13) = amp (K+12)/2 by unfold amp; rw [pow_succ]; ring]
    linarith

end
end DeepThought.ClockBudget
