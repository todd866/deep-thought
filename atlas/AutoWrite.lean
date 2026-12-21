import FoldWrite
namespace DeepThought.AutoWrite
open DeepThought.FoldWrite MeasureTheory Finset
open scoped Classical
noncomputable section
variable {X : Type*} (F : X → X) (P : X → Bool) {a h : ℕ}

def Start (a h : ℕ) : Set X :=
  {x | ∀ i < a+h, P (F^[i] x) = decide (i < a)}

theorem clash (ha : 0 < a) (hh : 0 < h) {x : X} (go : x ∈ Start F P a h)
    {i : ℕ} (hi : 0 < i) (lt : i < a+h) : F^[i] x ∉ Start F P a h := by
  intro again
  have u := again (a-i) (by omega)
  rw [← Function.iterate_add_apply,go _ (by omega)] at u
  simp only [decide_eq_decide] at u
  omega

theorem cost [Fintype X] (inj : Function.Injective F) (ha : 0 < a) (hh : 0 < h)
    {x : X} (go : x ∈ Start F P a h) : a+h ≤ Fintype.card X := by
  have diff (i j : Fin (a+h)) (l : i < j) : F^[i.val] x ≠ F^[j.val] x := by
    intro e
    have same : F^[j.val-i.val] x = x := by
      apply inj.iterate i.val
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le (by omega)]
      exact e.symm
    apply clash F P ha hh go (i := j.val-i.val) (by omega) (by omega)
    rwa [same]
  have one : Function.Injective (fun i : Fin (a+h) => F^[i.val] x) := by
    intro i j eq
    rcases lt_trichotomy i j with l|e|l
    · exact (diff i j l eq).elim
    · exact e
    · exact (diff j i l eq.symm).elim
  simpa using Fintype.card_le_of_injective _ one

section Probability
variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem frequency (ha : 0 < a) (hh : 0 < h) (pres : MeasurePreserving F μ μ)
    {A : Set X} (meas : MeasurableSet A) (sub : A ⊆ Start F P a h) :
    ((a+h : ℕ) : ℝ) * μ.real A ≤ 1 := by
  let u (i : ℕ) := (F^[i] ⁻¹' A).indicator (fun _ => (1 : ℝ))
  have m (i : ℕ) := (pres.iterate i).measurable meas
  have integ (i : ℕ) : Integrable (u i) μ := (integrable_const (1:ℝ)).indicator (m i)
  have val (i : ℕ) : (∫ x, u i x ∂μ) = μ.real A := by
    unfold u
    rw [integral_indicator (m i),setIntegral_const]
    simp [measureReal_def,(pres.iterate i).measure_preimage meas.nullMeasurableSet]
  have cap (x : X) : ∑ i ∈ range (a+h), u i x ≤ 1 := by
    have diff (i j : ℕ) (l : i < j) (b : j < a+h)
        (v : F^[i] x ∈ A) (w : F^[j] x ∈ A) : False := by
      apply clash F P ha hh (sub v) (i := j-i) (by omega) (by omega)
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel l.le]
      exact sub w
    by_cases e : ∃ i < a+h, F^[i] x ∈ A
    · obtain ⟨i,l,v⟩ := e
      rw [sum_eq_single_of_mem i (mem_range.mpr l)]
      · simp [u,v]
      · intro j hj ne
        have w : F^[j] x ∉ A := by
          intro z
          rcases ne.lt_or_gt with r|r
          · exact diff _ _ r l z v
          · exact diff _ _ r (mem_range.mp hj) v z
        simp [u,w]
    · push Not at e
      rw [sum_eq_zero (fun i hi => by simp [u,e i (mem_range.mp hi)])]
      norm_num
  have bound := integral_mono (integrable_finsetSum (range (a+h)) (fun i _ => integ i))
    (integrable_const (1:ℝ)) cap
  rw [integral_finsetSum _ (fun i _ => integ i)] at bound
  simpa [val] using bound

theorem permanent_null (pres : MeasurePreserving F μ μ) {A : Set X} (meas : MeasurableSet A)
    (last : ∀ x ∈ A, P x = true ∧ ∀ t : ℕ, 0 < t → P (F^[t] x) = false) :
    μ.real A = 0 := by
  by_contra ne
  have pos : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm ne)
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / μ.real A)
  have sub : A ⊆ Start F P 1 (n+1) := by
    intro x hx i _
    cases i with
    | zero => simpa using (last x hx).1
    | succ i => simpa using (last x hx).2 (i+1) (by omega)
  have q := frequency F P (by decide) (by omega) pres meas sub
  push_cast at q
  nlinarith [(div_lt_iff₀ pos).mp hn]
end Probability

theorem no_last [Fintype X] (inj : Function.Injective F) (x : X) (hx : P x = true) :
    ∃ t : ℕ, 0 < t ∧ P (F^[t] x) = true := by
  by_contra! h
  have go : x ∈ Start F P 1 (Fintype.card X+1) := by
    intro i _
    cases i with
    | zero => simpa using hx
    | succ i => simpa using h (i+1) (by omega)
  have u := cost F P inj (by decide) (by omega) go
  omega

variable {N : ℕ} [NeZero N]

def gate (a : ℕ) (b : Bool) : ZMod N → ZMod N := if b then pulse else hold a
def joint (a : ℕ) (z : X × ZMod N) := (F z.1,gate a (P z.1) z.2)

theorem reversible_joint (a : ℕ) (bij : Function.Bijective F) :
    Function.Bijective (joint (N := N) F P a) := by
  have good (b) : Function.Bijective (gate (N := N) a b) := by
    have i : Function.Injective (gate (N := N) a b) := by
      cases b
      · exact reversible a
      · exact fun _ _ e => add_right_cancel e
    exact ⟨i,Finite.surjective_of_injective i⟩
  constructor
  · rintro ⟨x,u⟩ ⟨y,v⟩ e
    have eq : x = y := bij.1 (congrArg Prod.fst e)
    subst y
    exact Prod.ext rfl ((good (P x)).1 (congrArg Prod.snd e))
  · rintro ⟨y,v⟩
    obtain ⟨x,rfl⟩ := bij.2 y
    obtain ⟨u,rfl⟩ := (good (P x)).2 v
    exact ⟨(x,u),rfl⟩

omit [NeZero N] in
theorem controller (a i : ℕ) (x : X) (u : ZMod N) :
    ((joint F P a)^[i] (x,u)).1 = F^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' F]
    exact congrArg F ih

omit [NeZero N] in
theorem trajectory {x : X} (go : x ∈ Start F P a h) (u : ZMod N) (j : ℕ) (hj : j ≤ h) :
    ((joint F P a)^[a+j] (x,u)).2 = (hold a)^[j] (pulse^[a] u) := by
  have on (i : ℕ) (hi : i ≤ a) : ((joint F P a)^[i] (x,u)).2 = pulse^[i] u := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' pulse]
      simp only [joint,controller,go i (by omega),gate,ite_eq_left (decide_eq_true (by omega : i < a)),
        ih (by omega)]
  induction j with
  | zero => exact on a le_rfl
  | succ j ih =>
    rw [← Nat.add_assoc,Function.iterate_succ_apply',Function.iterate_succ_apply' (hold a)]
    simp only [joint,controller,go (a+j) (by omega),gate,
      ite_eq_right (by simp : ¬ decide (a+j < a) = true),ih (by omega)]

theorem written {x : X} (go : x ∈ Start F P a h) (bound : 2*a ≤ N)
    (u : ZMod N) (pre : bit a u = true) (j : ℕ) (hj : j ≤ h) :
    bit a ((joint F P a)^[a+j] (x,u)).2 = false := by
  rw [trajectory F P go u j hj]
  exact initialized bound u pre j

theorem ring_start [NeZero (a+h)] :
    0 ∈ Start (pulse (N := a+h)) (bit a) a h := by
  intro i hi
  rw [advance,zero_add]
  simp [bit,ZMod.val_natCast_of_lt hi]

def flow (i : ℤ) := i+1
def band (a : ℕ) (i : ℤ) := decide (0 ≤ i ∧ i < a)

theorem flow_bijective : Function.Bijective flow :=
  ⟨fun _ _ e => add_right_cancel e,fun y => ⟨y-1,by simp [flow]⟩⟩

theorem once (a h : ℕ) : 0 ∈ Start flow (band a) a h := by
  intro i _

  have e : flow^[i] 0 = i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih (by omega),Nat.cast_succ]; rfl
  simp [e,band]

theorem indefinite (bound : 2*a ≤ N) (u : ZMod N) (pre : bit a u = true) (j : ℕ) :
    bit a ((joint flow (band a) a)^[a+j] (0,u)).2 = false :=
  written flow (band a) (once a j) bound u pre j le_rfl

theorem after_deadline [Fintype X] (inj : Function.Injective F) (x : X)
    (hx : P x = true) (k : ℕ) : ∃ t : ℕ, k < t ∧ P (F^[t] x) = true := by
  induction k with
  | zero => exact no_last F P inj x hx
  | succ k ih =>
    obtain ⟨t,lt,h⟩ := ih
    obtain ⟨j,pos,v⟩ := no_last F P inj _ h
    exact ⟨j+t,by omega,by rw [Function.iterate_add_apply]; exact v⟩

theorem permanent_write_null [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (pres : MeasurePreserving F μ μ) {A : Set X} (meas : MeasurableSet A)
    (writes : ∀ x ∈ A, P x = true ∧ ∀ t : ℕ, a ≤ t → P (F^[t] x) = false) :
    μ.real A = 0 := by
  apply permanent_null _ P (pres.iterate a) meas
  intro x hx
  refine ⟨(writes x hx).1,fun t ht => ?_⟩
  rw [← Function.iterate_mul]
  exact (writes x hx).2 _ (Nat.le_mul_of_pos_right a ht)

theorem unique_start [NeZero (a+h)] (ha : 0 < a) (hh : 0 < h) :
    Start (pulse (N := a+h)) (bit a) a h = {0} := by
  ext x
  constructor
  · intro e
    change x = 0
    by_contra ne
    have p : 0 < x.val := by
      by_contra! w
      exact ne (by simpa using congrArg (fun t : ℕ => (t : ZMod (a+h))) (Nat.eq_zero_of_le_zero w))
    apply clash _ _ ha hh ring_start p x.val_lt
    rwa [advance,zero_add,ZMod.natCast_zmod_val]
  · rintro rfl
    exact ring_start

end
end DeepThought.AutoWrite
