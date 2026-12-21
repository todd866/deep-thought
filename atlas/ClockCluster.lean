import ClockStarts
namespace DeepThought.ClockCluster
open DeepThought.ClockStarts MeasureTheory Finset
open scoped Classical
noncomputable section
variable {X : Type} (F : X → X) (C : X → ℕ) (N e : ℕ)

def starts (x : X) := (range (length N e)).filter fun i => F^[i] x ∈ good F C N e

theorem size (x : X) : count F C N e x = ((starts F C N e x).card : ℝ) := by
  unfold count hit starts
  rw [← sum_filter]
  simp

theorem slots (h : width e ≤ N) (x : X) (a : x ∈ good F C N e)
    (full : count F C N e x = width e) (i : ℕ) (hi : i < width e) :
    F^[i] x ∈ good F C N e ∨ F^[N+i] x ∈ good F C N e := by
  let s := starts F C N e x
  let f (j : ℕ) := if j < N then j else j-N
  have bound (j : ℕ) (hj : j ∈ s) : j < width e ∨ (N < j ∧ j < N+width e) := by
    obtain ⟨b,c⟩ := mem_filter.mp hj
    have l := mem_range.mp b
    unfold length at l
    have u : ¬ (width e ≤ j ∧ j ≤ N) := fun t => forbidden F C N e x 0 j a c (by omega) (by omega)
    omega
  have sub : s.image f ⊆ range (width e) := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    have := bound j hj
    apply mem_range.mpr
    unfold f
    split <;> omega
  have inj : Set.InjOn f s := by
    intro j hj k hk same
    have u := bound j hj
    have v := bound k hk
    have p := forbidden F C N e x j k (mem_filter.mp hj).2 (mem_filter.mp hk).2
    have q := forbidden F C N e x k j (mem_filter.mp hk).2 (mem_filter.mp hj).2
    have p1 : ¬ (j+width e ≤ k ∧ k ≤ j+N) := fun t => p t.1 t.2
    have q1 : ¬ (k+width e ≤ j ∧ j ≤ k+N) := fun t => q t.1 t.2
    unfold f at same
    split_ifs at same <;> omega
  have eq : s.image f = range (width e) := by
    apply eq_of_subset_of_card_le sub
    rw [card_image_of_injOn inj,card_range]
    rw [size] at full
    exact le_of_eq (by exact_mod_cast full.symm)
  obtain ⟨j,hj,fj⟩ := mem_image.mp (eq.symm ▸ mem_range.mpr hi : i ∈ s.image f)
  have b := (mem_filter.mp hj).2
  unfold f at fj
  by_cases l : j < N
  · rw [ite_eq_left l] at fj
    exact Or.inl (fj ▸ b)
  · have z : j = N+i := by split at fj <;> omega
    exact Or.inr (z ▸ b)

theorem cluster (h : width e < N) (x : X) (a : x ∈ good F C N e)
    (b : F x ∉ good F C N e) (full : count F C N e x = width e)
    (i : ℕ) (hi : i < length N e) :
    F^[i] x ∈ good F C N e ↔ i = 0 ∨ N < i := by
  have off (j : ℕ) (hj : j+1 < width e) : F^[j+1] x ∉ good F C N e := by
    induction j with
    | zero => exact b
    | succ j ih =>
      have late := (slots F C N e h.le x a full (j+1) (by omega)).resolve_left (ih (by omega))
      intro bad
      exact forbidden F C N e x _ _ bad late (by omega) (by omega)
  unfold length at hi
  constructor
  · intro hit
    have u : ¬ (width e ≤ i ∧ i ≤ N) := fun t => forbidden F C N e x 0 i a hit (by omega) (by omega)
    cases i with
    | zero => exact Or.inl rfl
    | succ j =>
      have z : ¬ j+1 < width e := fun l => off j l hit
      omega
  · rintro (rfl|l)
    · exact a
    obtain ⟨j,z⟩ : ∃ j, i = N+(j+1) := ⟨i-N-1,by omega⟩
    rw [z]
    exact (slots F C N e h.le x a full (j+1) (by omega)).resolve_left (off j (by omega))

theorem anchored (h : width e < N) (x : X) (a : x ∈ good F C N e)
    (b : F x ∉ good F C N e) (full : ∀ i : ℕ, count F C N e (F^[i] x) = width e)
    (i : ℕ) (hi : i ≤ N - 2*e) :
    C (F^[i] (F^[length N e] x)) = i+e := by
  have z := slide F C N e x
  rw [show count F C N e (F x) = _ from full 1,show count F C N e x = _ from full 0] at z
  have l : F^[length N e] x ∈ good F C N e := by
    by_contra bad
    simp [hit,a,bad] at z
  have first : F^[N+1] x ∈ good F C N e := by
    by_cases p : e = 0
    · simpa [length,width,p] using l
    exact (cluster F C N e h x a b (full 0) (N+1) (by unfold length width; omega)).mpr (by omega)
  have v := (first (2*e+i) (by unfold width at h; omega)).2
  rw [← Function.iterate_add_apply,show 2*e+i+(N+1) = i+length N e by unfold length width;omega,
    Function.iterate_add_apply] at v
  have r := (l i (by omega)).1
  omega

theorem saturated [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : width e ≤ N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N e))
    (sat : length N e * μ.real (good F C N e) = width e) :
    ∀ᵐ x ∂μ, count F C N e x = width e := by
  obtain ⟨it,q⟩ := average F C N e pres meas
  have eq : (∫ x, (width e : ℝ) - count F C N e x ∂μ) = 0 := by
    rw [integral_sub (integrable_const _) it,integral_const,q,sat]
    simp
  have z := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => sub_nonneg.mpr (cap F C N e h x))
    ((integrable_const _).sub it)).mp eq
  filter_upwards [z] with x hx
  exact (sub_eq_zero.mp hx).symm

theorem critical (x : X) :
    count F C (width e) e x = width e ↔ ∀ i < width e,
    hit F C (width e) e (F^[i] x) + hit F C (width e) e (F^[width e+i] x) = 1 := by
  let f (i : ℕ) := hit F C (width e) e (F^[i] x)
  have le (i : ℕ) (_ : i ∈ range (width e)) : f i + f (width e+i) ≤ (1 : ℝ) := by
    have bad := forbidden F C (width e) e x i (width e+i)
    unfold f hit
    split_ifs with a b
    · exact (bad a b (by omega) (by omega)).elim
    all_goals norm_num
  change (∑ i ∈ range (width e+width e), f i) = _ ↔ _
  rw [sum_range_add,← sum_add_distrib]
  have s : (∑ _i ∈ range (width e), (1 : ℝ)) = width e := by simp
  rw [← s,sum_eq_sum_iff_of_le le]
  simp only [mem_range,f]

def lowHigh (p : X → Bool) (x : X) := if p x then e else e+1

theorem realise (p : X → Bool) (flip : ∀ x, p (F^[width e] x) = !(p x)) (x : X) :
    x ∈ good F (lowHigh e p) (width e) e ↔ p x = true := by
  constructor
  · intro ok
    have u := (ok 0 (by omega)).1
    cases a : p x <;> simp [lowHigh,a] at *
  · intro a i hi
    by_cases z : i = 0
    · simp [lowHigh,z,a]
    by_cases l : i = width e
    · rw [l]
      simp only [lowHigh,flip,a]
      unfold width
      simp
      omega
    unfold lowHigh
    unfold width at hi l
    split <;> constructor <;> omega

theorem optimal (p : X → Bool) (flip : ∀ x, p (F^[width e] x) = !(p x)) (x : X) :
    count F (lowHigh e p) (width e) e x = width e := by
  apply (critical F _ e x).mpr
  intro i _
  rw [Function.iterate_add_apply]
  simp only [hit,realise F e p flip,flip]
  cases p (F^[i] x) <;> simp

def pattern (v : Fin (width e) → Bool) (i : ℕ) :=
  let b := v ⟨i % width e,Nat.mod_lt _ (by unfold width; omega)⟩
  if i / width e % 2 = 0 then b else !b

theorem patternFlip (v : Fin (width e) → Bool) (i : ℕ) :
    pattern e v (Nat.succ^[width e] i) = !(pattern e v i) := by
  have pos : 0 < width e := by unfold width; omega
  rw [Nat.succ_iterate]
  simp only [pattern,Nat.add_mod_right,Nat.add_div_right _ pos]
  split_ifs <;> first | omega | rfl | simp

theorem arbitrary (v : Fin (width e) → Bool) (i : Fin (width e)) :
    i.val ∈ good Nat.succ (lowHigh e (pattern e v)) (width e) e ↔ v i = true := by
  rw [realise Nat.succ e _ (patternFlip e v)]
  simp [pattern,Nat.mod_eq_of_lt i.isLt,Nat.div_eq_of_lt i.isLt]

theorem findEnd (h : width e ≤ N) (x : X) (full : count F C N e x = width e) :
    ∃ t : ℕ, F^[t] x ∈ good F C N e ∧ F (F^[t] x) ∉ good F C N e := by
  rw [size] at full
  have pos : 0 < (starts F C N e x).card := by
    have eq : (starts F C N e x).card = width e := by exact_mod_cast full
    rw [eq]
    unfold width
    omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have start := (mem_filter.mp hi).2
  by_contra! bad
  have every (k : ℕ) : F^[i+k] x ∈ good F C N e := by
    induction k with
    | zero => exact start
    | succ k ih =>
      rw [← Nat.add_assoc,Function.iterate_succ_apply']
      exact bad _ ih
  exact forbidden F C N e x i (i+width e) start (every _) le_rfl (by omega)

theorem law [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : width e < N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N e))
    (sat : length N e * μ.real (good F C N e) = width e) :
    ∀ᵐ x ∂μ, ∃ t : ℕ, ∀ i < length N e,
      (F^[i] (F^[t] x) ∈ good F C N e ↔ i = 0 ∨ N < i) := by
  have all : ∀ᵐ x ∂μ, ∀ j : ℕ, count F C N e (F^[j] x) = width e := by
    apply ae_all_iff.mpr
    intro j
    exact (pres.iterate j).quasiMeasurePreserving.ae (saturated F C N e h.le pres meas sat)
  filter_upwards [all] with x hx
  obtain ⟨t,a,b⟩ := findEnd F C N e h.le x (hx 0)
  exact ⟨t,cluster F C N e h _ a b (hx t)⟩
end
end DeepThought.ClockCluster
