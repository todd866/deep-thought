import Mathlib
namespace DeepThought.BlankRecurrence
open MeasureTheory Finset
open scoped Classical
noncomputable section

variable {X M : Type} (F : X → X) (U : X → Equiv.Perm M) (b : M)

def run (x : X) : ℕ → Equiv.Perm M
  | 0 => Equiv.refl _
  | t+1 => (run x t).trans (U (F^[t] x))

theorem compose (x : X) (i j : ℕ) :
    run F U x (i+j) = (run F U x i).trans (run F U (F^[i] x) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,run,ih,run]
    rw [Nat.add_comm i j,Function.iterate_add_apply]
    rfl

variable (A : Set X)

def gap (t : ℕ) : Set X :=
  {x | x ∈ A ∧ ∀ i : ℕ, 0 < i → i ≤ t → F^[i] x ∈ A → run F U x i b ≠ b}

theorem packing [Fintype M] (x : X) (H : ℕ) :
    ((range H).filter (fun i => F^[i] x ∈ gap F U b A (H-1-i))).card ≤ Fintype.card M := by
  let tag (i : ℕ) := (run F U x i).symm b
  have sep (i j : ℕ) (lt : i < j) (hj : j < H)
      (a : F^[i] x ∈ gap F U b A (H-1-i)) (c : F^[j] x ∈ gap F U b A (H-1-j)) :
      tag i ≠ tag j := by
    intro same
    apply a.2 (j-i) (by omega) (by omega)
    · rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le]
      exact c.1
    · have e : run F U x (i+(j-i)) (tag i) = b := by
        rw [Nat.add_sub_of_le lt.le,same]
        exact Equiv.apply_symm_apply _ _
      rw [compose,Equiv.trans_apply] at e
      simpa [tag] using e
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn tag (by intro i hi; exact mem_univ _)
  intro i hi j hj eq
  obtain ⟨a,c⟩ := mem_filter.mp hi
  obtain ⟨d,e⟩ := mem_filter.mp hj
  rcases lt_trichotomy i j with l|l|l
  · exact (sep i j l (mem_range.mp d) c e eq).elim
  · exact l
  · exact (sep j i l (mem_range.mp a) e c eq.symm).elim

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem budget [Fintype M] (pres : MeasurePreserving F μ μ)
    (meas : ∀ i, MeasurableSet (gap F U b A i)) (H : ℕ) :
    ∑ i ∈ range H, μ.real (gap F U b A i) ≤ Fintype.card M := by
  let u (i : ℕ) := (F^[i] ⁻¹' gap F U b A (H-1-i)).indicator (fun _ => (1 : ℝ))
  have m (i : ℕ) := (pres.iterate i).measurable (meas (H-1-i))
  have integ (i : ℕ) : Integrable (u i) μ := (integrable_const (1:ℝ)).indicator (m i)
  have val (i : ℕ) : (∫ x, u i x ∂μ) = μ.real (gap F U b A (H-1-i)) := by
    unfold u
    rw [integral_indicator (m i),setIntegral_const]
    simp [measureReal_def,(pres.iterate i).measure_preimage (meas _).nullMeasurableSet]
  have cap : (fun x => ∑ i ∈ range H, u i x) ≤ fun _ => (Fintype.card M : ℝ) := by
    intro x
    have h := packing F U b A x H
    simp only [u,Set.indicator_apply,Set.mem_preimage,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast h
  have bound := integral_mono (integrable_finsetSum (range H) (fun i _ => integ i))
    (integrable_const (Fintype.card M : ℝ)) cap
  rw [integral_finsetSum _ (fun i _ => integ i)] at bound
  simp only [val,integral_const,probReal_univ,one_smul] at bound
  rw [← Finset.sum_range_reflect (fun i => μ.real (gap F U b A i)) H]
  simpa only [Nat.sub_right_comm] using bound

theorem lastNull [Fintype M] (pres : MeasurePreserving F μ μ)
    (meas : ∀ i, MeasurableSet (gap F U b A i)) :
    μ (⋂ i, gap F U b A i) = 0 := by
  let D := ⋂ i, gap F U b A i
  by_contra h
  have pos : 0 < μ.real D := ENNReal.toReal_pos h (measure_ne_top _ _)
  obtain ⟨H,hH⟩ := exists_nat_gt ((Fintype.card M : ℝ) / μ.real D)
  have l : ∑ _ ∈ range H, μ.real D ≤ ∑ i ∈ range H, μ.real (gap F U b A i) :=
    sum_le_sum fun i _ => measureReal_mono (Set.iInter_subset _ i)
  have q := l.trans (budget F U b A pres meas H)
  simp at q
  exact (not_lt.mpr q) ((div_lt_iff₀ pos).mp hH)

theorem repeats [Fintype M] (pres : MeasurePreserving F μ μ)
    (meas : ∀ i, MeasurableSet (gap F U b A i)) :
    ∀ᵐ x ∂μ, x ∈ A → ∀ N : ℕ, ∃ i ≥ N, F^[i] x ∈ A ∧ run F U x i b = b := by
  have zero := lastNull F U b A pres meas
  have never : ∀ᵐ x ∂μ, ∀ t : ℕ, F^[t] x ∉ ⋂ i, gap F U b A i := by
    rw [ae_all_iff]
    intro t
    have avoid : ∀ᵐ x ∂μ, x ∉ ⋂ i, gap F U b A i := ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using zero)
    exact (pres.iterate t).quasiMeasurePreserving.ae avoid
  filter_upwards [never] with x hx
  intro a N
  induction N with
  | zero => exact ⟨0,le_rfl,a,rfl⟩
  | succ N ih =>
    obtain ⟨i,hi,c,r⟩ := ih
    have h := hx i
    simp only [Set.mem_iInter,gap,Set.mem_ofPred_eq,c,true_and] at h
    push Not at h
    obtain ⟨_,j,hj,_,e,q⟩ := h
    refine ⟨i+j,by omega,?_,?_⟩
    · rwa [Nat.add_comm,Function.iterate_add_apply]
    · rw [compose,Equiv.trans_apply,r,q]

theorem instantaneous [Fintype M] {D Y : Type} (see : X → D) (out : M → D → Y)
    (target : X → Y) (pres : MeasurePreserving F μ μ)
    (meas : ∀ i, MeasurableSet (gap F U b {x | out b (see x) ≠ target x} i))
    (settles : ∀ᵐ x ∂μ, ∃ N : ℕ, ∀ t ≥ N,
      out (run F U x t b) (see (F^[t] x)) = target (F^[t] x)) :
    ∀ᵐ x ∂μ, out b (see x) = target x := by
  filter_upwards [settles, repeats F U b _ pres meas] with x h r
  obtain ⟨N,ok⟩ := h
  by_contra bad
  obtain ⟨t,ht,a,e⟩ := r bad N
  exact a (by simpa only [e] using ok t ht)

end
end DeepThought.BlankRecurrence
