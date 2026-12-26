import RegisterVolume

namespace DeepThought.RegisterEcho
open DeepThought.RegisterVolume DeepThought.AnalogOverwrite MeasureTheory Filter
noncomputable section
abbrev Point := ℝ × ℝ

def gap (z : Point) : Prop := ¬ active z.1 z.2

theorem reverseStep (z : Point) : machine (machine z).swap = z.swap := by
  change (exchange (exchange z).swap.swap).swap = z.swap
  rw [Prod.swap_swap,involution z]

theorem rewind (z : Point) (n : ℕ) :
    machine^[n] (machine^[n] z).swap = z.swap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' machine n z,Function.iterate_succ_apply,reverseStep,ih]

theorem echo (z : Point) (i : ℕ) (h : gap (machine^[i] z)) :
    machine^[2*i+1] z = z.swap := by
  have hs : machine (machine^[i] z) = (machine^[i] z).swap := by
    change (exchange _).swap = _
    simp only [exchange,show ¬ active (machine^[i] z).1 (machine^[i] z).2 from h,ite_false]
  rw [show 2*i+1 = i+(i+1) by omega,Function.iterate_add_apply,
    Function.iterate_succ_apply' machine i z,hs,rewind]

theorem twoGaps (z : Point) {i j : ℕ} (lt : i < j)
    (a : gap (machine^[i] z)) (b : gap (machine^[j] z)) :
    machine^[2*(j-i)] z = z := by
  apply machine.injective.iterate (2*i+1)
  rw [← Function.iterate_add_apply,show 2*i+1+2*(j-i) = 2*j+1 by omega,
    echo z j b,echo z i a]

def free (z : Point) := ∀ k : ℕ, 0 < k → machine^[k] z ≠ z

theorem firstGapNull {μ : Measure Point} [IsFiniteMeasure μ]
    (pres : MeasurePreserving machine μ μ)
    (meas : MeasurableSet {z | free z ∧ gap z}) :
    μ {z | free z ∧ gap z} = 0 := by
  by_contra pos
  obtain ⟨z,h,n,hn,b⟩ := pres.conservative.exists_mem_iterate_mem meas.nullMeasurableSet pos
  exact h.1 (2*(n-0)) (by omega) (twoGaps z (i := 0) (by omega : 0 < n) h.2 b.2)

theorem stationary {μ : Measure Point} [IsFiniteMeasure μ]
    (pres : MeasurePreserving machine μ μ)
    (meas : MeasurableSet {z | free z ∧ gap z}) :
    ∀ᵐ z ∂μ, free z → ∀ n : ℕ, ¬ gap (machine^[n] z) := by
  have base : ∀ᵐ z ∂μ, z ∉ {z | free z ∧ gap z} :=
    ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using firstGapNull pres meas)
  have all : ∀ᵐ z ∂μ, ∀ n : ℕ, machine^[n] z ∉ {z | free z ∧ gap z} := by
    rw [ae_all_iff]
    exact fun n => (pres.iterate n).quasiMeasurePreserving.ae base
  filter_upwards [all] with z hz
  intro h n g
  apply hz n
  refine ⟨?_,g⟩
  intro k hk eq
  apply h k hk
  apply machine.injective.iterate n
  rwa [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply]

theorem stack (z : Point) (n : ℕ) (hn : 0 < n)
    (h : ∀ i < n, ¬ gap (machine^[i] z)) : z.2 ∈ reachable n := by
  induction n generalizing z with
  | zero => omega
  | succ n ih =>
    have a : active z.1 z.2 := not_not.mp (h 0 (by omega))
    have t : (machine z).2 = pop (decode z.2) z.2 := by
      change (exchange z).1 = _
      simp only [exchange,a,ite_true]
    have e : push (decode z.2) (pop (decode z.2) z.2) = z.2 :=
      Equiv.apply_symm_apply (DeepThought.AnalogOverwrite.reversible
        (by norm_num : (0:ℝ)<1/4) (1/32) 2 (decode z.2)) z.2
    have p : pop (decode z.2) z.2 ∈ reachable n := by
      by_cases b : n = 0
      · rw [b]; exact a.2.2
      rw [← t]
      apply ih _ (by omega)
      intro i hi
      simpa only [Function.iterate_succ_apply] using h (i+1) (by omega)
    exact e ▸ reachableStep a.2.1 p

def late (z : Point) (n : ℕ) := ∀ k : ℕ, 0 < k → k ≤ 4*n → machine^[k] z ≠ z

theorem tail {μ : Measure Point} [IsProbabilityMeasure μ] {D r : ℝ}
    (h₁ : regular μ Prod.fst D r) (h₂ : regular μ Prod.snd D r)
    (n : ℕ) (hn : 0 < n) : μ.real {z | late z n} ≤ 2*D*(3*r)^n := by
  have sub : {z | late z n} ⊆ {z : Point | z.1 ∈ reachable n} ∪ {z : Point | z.2 ∈ reachable n} := by
    intro z h
    by_cases g : ∃ i < n, gap (machine^[i] z)
    · obtain ⟨i,hi,a⟩ := g
      left
      apply stack z.swap n hn
      intro j hj b
      apply h ((2*j+1)+(2*i+1)) (by omega) (by omega)
      rw [Function.iterate_add_apply,echo z i a,echo z.swap j b,Prod.swap_swap]
    · right
      push Not at g
      exact stack z n hn g
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  exact (add_le_add (cover n h₁) (cover n h₂)).trans (le_of_eq (by ring))

theorem periodicAlmostSurely {μ : Measure Point} [IsProbabilityMeasure μ] {D r : ℝ}
    (h₁ : regular μ Prod.fst D r) (h₂ : regular μ Prod.snd D r)
    (hr : 0 ≤ r) (lt : 3*r < 1) : μ.real {z | free z} = 0 := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 3*r) lt).const_mul (2*D)
  rw [mul_zero] at lim
  apply le_antisymm _ measureReal_nonneg
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  exact (measureReal_mono (show {z | free z} ⊆ {z | late z n} from
    fun _ h k hk _ => h k hk)).trans (tail h₁ h₂ n hn)

end
end DeepThought.RegisterEcho
