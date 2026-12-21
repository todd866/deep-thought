import ClockMemory

namespace DeepThought.ClockGate
open DeepThought.ClockStarts DeepThought.ClockMemory MeasureTheory
open scoped Classical
noncomputable section
variable {X S : Type*} (F : X → X) (C : X → ℕ) (N e : ℕ)
  (R : X → S) (g : S → S)

/-- A successful start carrying a register value no input could produce. -/
def omitted := {x | x ∈ good F C N e ∧ R x ∉ Set.range g}

/-- Charge only failures between two successful starts one window apart. -/
def errors := {x | x ∈ both F C N e 1 ∧ R (F^[length N e] x) ≠ g (R x)}

theorem cover :
    F^[length N e] ⁻¹' omitted F C N e R g ⊆
      ((F^[length N e] ⁻¹' good F C N e) \ both F C N e 1) ∪ errors F C N e R g := by
  intro x hx
  by_cases a : x ∈ both F C N e 1
  · exact Or.inr ⟨a,fun eq => hx.2 ⟨R x,eq.symm⟩⟩
  exact Or.inl ⟨hx.1,a⟩

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem budget (h : width e ≤ N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N e)) (mo : MeasurableSet (omitted F C N e R g)) :
    μ.real (omitted F C N e R g) ≤
      ((width e : ℝ) - length N e * μ.real (good F C N e)) + μ.real (errors F C N e R g) := by
  have shift (A : Set X) (m : MeasurableSet A) :
      μ.real (F^[length N e] ⁻¹' A) = μ.real A := by
    simp only [measureReal_def,(pres.iterate _).measure_preimage m.nullMeasurableSet]
  have sub : both F C N e 1 ⊆ F^[length N e] ⁻¹' good F C N e := by
    simp only [both,one_mul]; exact Set.inter_subset_right
  have mb : MeasurableSet (both F C N e 1) := meas.inter ((pres.iterate _).measurable meas)
  rw [← shift _ mo]
  refine (measureReal_mono (cover F C N e R g)).trans ((measureReal_union_le _ _).trans ?_)
  rw [measureReal_sdiff sub mb,shift _ meas]
  have p := memory F C N e h pres meas 1
  simp only [Nat.cast_one,one_mul] at p
  linarith

theorem permutation [Finite S] (h : width e ≤ N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N e)) (mo : MeasurableSet (omitted F C N e R g))
    (margin : ∀ s : S, ((width e : ℝ) - length N e * μ.real (good F C N e)) +
      μ.real (errors F C N e R g) < μ.real {x | x ∈ good F C N e ∧ R x = s}) :
    Function.Bijective g := by
  apply Finite.surjective_iff_bijective.mp
  intro s
  by_contra miss
  have sub : {x | x ∈ good F C N e ∧ R x = s} ⊆ omitted F C N e R g := by
    intro x hx
    exact ⟨hx.1,fun ⟨t,eq⟩ => miss ⟨t,eq.trans hx.2⟩⟩
  exact (not_lt_of_ge ((measureReal_mono sub).trans (budget F C N e R g h pres meas mo))) (margin s)

/- For exact runs, a false zero excludes every possible start in the past window. -/
omit [MeasurableSpace X] in
theorem dark (x : X) (zero : C (F^[N] x) = 0) (bad : F^[N] x ∉ good F C N 0) :
    count F C N 0 x = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have le : i ≤ N := by simpa [length,width] using Finset.mem_range.mp hi
  have fail : F^[i] x ∉ good F C N 0 := by
    intro a
    have t := (a (N-i) (by omega)).2
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel le,zero] at t
    have eq : i = N := by omega
    exact bad (eq ▸ a)
  simp [hit,fail]

theorem false_zero (h : width 0 ≤ N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N 0)) (mz : MeasurableSet {x | C x = 0}) :
    μ.real ({x | C x = 0} \ good F C N 0) ≤
      1 - length N 0 * μ.real (good F C N 0) := by
  let B := {x | C x = 0} \ good F C N 0
  have mb : MeasurableSet B := mz.diff meas
  have mp := (pres.iterate N).measurable mb
  obtain ⟨i,q⟩ := average F C N 0 pres meas
  have pt (x : X) : (F^[N] ⁻¹' B).indicator (fun _ => (1:ℝ)) x ≤ 1 - count F C N 0 x := by
    by_cases a : x ∈ F^[N] ⁻¹' B
    · rw [Set.indicator_of_mem a,dark F C N x a.1 a.2,sub_zero]
    rw [Set.indicator_of_notMem a]
    exact sub_nonneg.mpr (by simpa [width] using cap F C N 0 h x)
  have b := integral_mono ((integrable_const (1:ℝ)).indicator mp) ((integrable_const 1).sub i) pt
  simp only [Pi.sub_apply] at b
  rw [integral_indicator mp,setIntegral_const,integral_sub (integrable_const _) i,integral_const,q] at b
  simpa [measureReal_def,(pres.iterate N).measure_preimage mb.nullMeasurableSet] using b

theorem trigger (h : width 0 ≤ N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N 0)) (mz : MeasurableSet {x | C x = 0})
    (sat : length N 0 * μ.real (good F C N 0) = 1) :
    ∀ᵐ x ∂μ, C x = 0 ↔ x ∈ good F C N 0 := by
  have b := false_zero F C N h pres meas mz
  rw [sat,sub_self] at b
  have z := (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm b measureReal_nonneg)
  have ok : ∀ᵐ x ∂μ, x ∉ ({x | C x = 0} \ good F C N 0) := by
    rw [ae_iff]; simp only [not_not]; exact z.resolve_right (measure_ne_top _ _)
  filter_upwards [ok] with x hx
  constructor
  · exact fun a => Classical.byContradiction fun na => hx ⟨a,na⟩
  intro a
  simpa using (a 0 (Nat.zero_le _)).1

/-- Update on entering phase zero. -/
def machine (u : Equiv.Perm S) : Equiv.Perm (ZMod (N+1) × S) where
  toFun p := (p.1 + 1, if p.1 + 1 = 0 then u p.2 else p.2)
  invFun p := (p.1 - 1, if p.1 = 0 then u.symm p.2 else p.2)
  left_inv := by rintro ⟨z,s⟩; by_cases a : z + 1 = 0 <;> simp [a]; exact (eq_neg_of_add_eq_zero_left a).symm
  right_inv := by rintro ⟨z,s⟩; by_cases a : z = 0 <;> simp [a]

theorem hold (u : Equiv.Perm S) (s : S) (i : ℕ) (hi : i ≤ N) :
    (machine N u)^[i] (0,s) = ((i : ZMod (N+1)),s) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have nz : (i : ZMod (N+1)) + 1 ≠ 0 := by
      intro a
      have b := ZMod.val_natCast_of_lt (show i+1 < N+1 by omega)
      rw [Nat.cast_add,Nat.cast_one,a,ZMod.val_zero] at b
      omega
    rw [Function.iterate_succ_apply',ih (by omega)]
    simp [machine,nz]

theorem execute (u : Equiv.Perm S) (s : S) :
    (machine N u)^[N+1] (0,s) = (0,u s) := by
  have z : (N : ZMod (N+1)) + 1 = 0 := by
    simp
  rw [Function.iterate_succ_apply',hold N u s N le_rfl]
  simp [machine,z]

theorem starts (u : Equiv.Perm S) (z : ZMod (N+1)) (s : S) :
    (z,s) ∈ good (machine N u) (fun p => p.1.val) N 0 ↔ z = 0 := by
  constructor
  · intro a
    simpa using (a 0 (Nat.zero_le _)).1
  rintro rfl i hi
  rw [hold N u s i hi]
  simp [ZMod.val_natCast_of_lt (show i < N+1 by omega)]
end
end DeepThought.ClockGate
