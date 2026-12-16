import PhaseCharacter
import PhaseMargin

/-! Fix a displacement before choosing the initial point. Every continuous
readout in a given winding class realises the response of that class's
character at some initial point. Different shifts may need different points. -/
namespace DeepThought.PhaseForce
open PhaseLift PhaseClass PhaseWeights PhaseCharacter PhaseMargin Real Set Finset
noncomputable section

variable {f h : Sensor} {k : ℕ → ℤ} {N : ℕ} {r : ℝ}

theorem balanced (u : C(Torus, ℝ)) (a : Torus) : ∃ z, u (a*z) = u z := by
  obtain ⟨p,_,top⟩ := isCompact_univ.exists_isMaxOn univ_nonempty u.continuous.continuousOn
  have bound (z : Torus) : u z ≤ u p := top (mem_univ z)
  let d := fun z => u (a*z) - u z
  have lo : d p ≤ 0 := sub_nonpos.mpr (bound _)
  have hi : 0 ≤ d (a⁻¹*p) := by
    unfold d
    rw [mul_inv_cancel_left]
    exact sub_nonneg.mpr (bound _)
  obtain ⟨z,zero⟩ := intermediate_value_univ p (a⁻¹*p)
    (show Continuous d by unfold d; fun_prop) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨lo,hi⟩)
  exact ⟨z,sub_eq_zero.mp zero⟩

theorem response (law : Composes h) (same : h.Homotopic f) (a : Torus) :
    ∃ z, f (a*z) = h a * f z := by
  obtain ⟨u,e⟩ := (logarithm h f).mp same
  obtain ⟨z,hz⟩ := balanced u a
  have equal := congrArg Circle.exp hz
  rw [e,e,law,div_eq_iff_eq_mul] at equal
  refine ⟨z,?_⟩
  rw [equal,mul_left_comm,div_mul_cancel]

def mass (N : ℕ) (k : ℕ → ℤ) : ℝ := ∑ i ∈ Finset.range N, |(k i:ℝ)|

def NoFlip (f : Sensor) (r : ℝ) :=
  ∀ a : Angles, (∀ i, |a i| ≤ r) → ∀ z, f (wrap a*z) ≠ -f z

theorem upper {a : Angles} (small : ∀ i, |a i| ≤ r) :
    |linear N k a| ≤ mass N k * r := by
  unfold mass
  rw [Finset.sum_mul]
  change |∑ i ∈ Finset.range N, (k i:ℝ)*a i| ≤ _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  ·
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (small i) (abs_nonneg _)

theorem safe (tight : mass N k * r < π) : NoFlip (weight N k) r := by
  intro a small z hit
  rw [character,← phases N k a,← neg_one_mul ((weight N k) z)] at hit
  have behind : Circle.exp (linear N k a) = -1 := mul_right_cancel hit
  have h := lt_of_le_of_lt (upper small) tight
  have e := Circle.arg_exp (neg_lt_of_abs_lt h) (lt_of_abs_lt h).le
  rw [behind,Circle.coe_neg,Circle.coe_one,Complex.arg_neg_one] at e
  exact (lt_of_abs_lt h).ne e.symm

def aligned (k : ℕ → ℤ) (s : ℝ) : Angles :=
  fun i => if (k i:ℝ) < 0 then -s else s

theorem worst (N : ℕ) (k : ℕ → ℤ) (s : ℝ) :
    linear N k (aligned k s) = mass N k * s := by
  unfold mass
  rw [Finset.sum_mul]
  change (∑ i ∈ Finset.range N, (k i:ℝ) * aligned k s i) = _
  apply Finset.sum_congr rfl
  intro i _
  unfold aligned
  split
  · rename_i neg
    rw [abs_of_neg neg]
    ring
  · rename_i pos
    rw [abs_of_nonneg (le_of_not_gt pos)]

theorem forced (same : (weight N k).Homotopic f) (hr : 0 ≤ r)
    (enough : π ≤ mass N k * r) : ¬ NoFlip f r := by
  have pos : 0 < mass N k := by
    by_contra! h
    exact pi_pos.not_ge (enough.trans (mul_nonpos_of_nonpos_of_nonneg h hr))
  let s := π / mass N k
  have bound : s ≤ r := (div_le_iff₀ pos).mpr (by rwa [mul_comm])
  have nonneg : 0 ≤ s := div_nonneg pi_pos.le pos.le
  have small (i : ℕ) : |aligned k s i| ≤ r := by
    unfold aligned
    split <;> simpa [abs_of_nonneg nonneg] using bound
  have flip : weight N k (wrap (aligned k s)) = -1 := by
    rw [← phases N k,worst,show mass N k * s = π from mul_div_cancel₀ _ pos.ne',half]
  obtain ⟨z,hz⟩ := response (character N k) same (wrap (aligned k s))
  rw [flip,neg_one_mul] at hz
  exact fun h => h _ small z hz

theorem optimum (N : ℕ) (k : ℕ → ℤ) (hr : 0 ≤ r) :
    (∃ g : Sensor, (weight N k).Homotopic g ∧ NoFlip g r) ↔ mass N k * r < π := by
  constructor
  · rintro ⟨g,same,h⟩
    exact lt_of_not_ge (fun e => forced same hr e h)
  · exact fun tight => ⟨_,ContinuousMap.Homotopic.refl _,safe tight⟩

end
end DeepThought.PhaseForce
