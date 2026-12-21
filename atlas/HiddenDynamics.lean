import Mathlib
namespace DeepThought.HiddenDynamics
open MeasureTheory
open scoped Classical ENNReal
noncomputable section
variable {S A : Type}

/-- Index zero is visible. Positive slots supply fresh symbols and
negative slots retain history. -/
abbrev Tape (S : Type) := ℤ → S

def step (law : A → S → S) (blank : S) (a : A) (z : Tape S) : Tape S :=
  fun i => if i = 0 then Equiv.swap blank (law a (z 0)) (z 1) else z (i+1)

def back (law : A → S → S) (blank : S) (a : A) (z : Tape S) : Tape S :=
  fun i => if i = 1 then Equiv.swap blank (law a (z (-1))) (z 0) else z (i-1)

theorem undo (law : A → S → S) (blank : S) (a : A) :
    Function.LeftInverse (back law blank a) (step law blank a) := by
  intro z; funext i
  by_cases h : i = 1
  · subst i; simp [step,back]
  simp [step,back,h,show i-1 ≠ 0 by omega]

theorem redo (law : A → S → S) (blank : S) (a : A) :
    Function.RightInverse (back law blank a) (step law blank a) := by
  intro z; funext i
  by_cases h : i = 0
  · subst i; simp [step,back]
  simp [step,back,h,show i+1 ≠ 1 by omega]

def fresh (blank : S) (z : Tape S) := ∀ i, 0 < i → z i = blank
def prepare (blank x : S) : Tape S := fun i => if i = 0 then x else blank

theorem copy (law : A → S → S) (blank : S) (a : A) (z : Tape S) (h : fresh blank z) :
    step law blank a z 0 = law a (z 0) ∧ fresh blank (step law blank a z) ∧
    step law blank a z (-1) = z 0 := by
  refine ⟨by simp [step,h 1 (by norm_num)],?_,by simp [step]⟩
  intro j hj
  simp [step,hj.ne',h (j+1) (by omega)]

/-- Record every visible state, including the initial one. -/
def trace (law : A → S → S) (x : S) : List A → List S
  | [] => [x]
  | a :: w => x :: trace law (law a x) w

theorem simulate (law : A → S → S) (blank : S) (z : Tape S) (h : fresh blank z)
    (w : List A) :
    (trace (step law blank) z w).map (fun v => v 0) = trace law (z 0) w := by
  induction w generalizing z with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨v,r,_⟩ := copy law blank a z h
    rw [trace,List.map_cons,ih _ r,v,trace]

theorem extension (law : A → S → S) (blank : S) :
    ∃ F : A → Tape S → Tape S, (∀ a, Function.Bijective (F a)) ∧
      ∀ x w, (trace F (prepare blank x) w).map (fun v => v 0) = trace law x w := by
  refine ⟨step law blank,fun a => ⟨(undo law blank a).injective,(redo law blank a).surjective⟩,?_⟩
  intro x w
  have h : fresh blank (prepare blank x) := by
    intro i hi; simp [prepare,hi.ne']
  simpa [prepare] using simulate law blank (prepare blank x) h w

/-- No verdict on the full response to all finite command words can
distinguish a law from this particular reversible realization. -/
theorem noVerdict (law : A → S → S) (blank : S)
    (verdict : (S → List A → List S) → Bool) :
    ∃ F : A → Tape S → Tape S, (∀ a, Function.Bijective (F a)) ∧
      verdict (fun x w => (trace F (prepare blank x) w).map (fun v => v 0)) =
      verdict (trace law) := by
  obtain ⟨F,rev,e⟩ := extension law blank
  exact ⟨F,rev,congrArg verdict (funext fun x => funext (e x))⟩

/- R k is the ensemble after k arbitrary set/clear commands. The
functions U are inverse updates. This formulation uses preimages so no
extra assumption about measurability of images is needed. -/
variable [MeasurableSpace S]
def pool (U : Bool → S → S) (B : Set S) : ℕ → Set S
  | 0 => B
  | k+1 => (U false ⁻¹' pool U B k) ∪ (U true ⁻¹' pool U B k)

def exactRelay (U : Bool → S → S) (B : Set S) (read : S → Bool) (n : ℕ) :=
  ∀ k < n, ∀ b x, U b x ∈ pool U B k → read x = b

theorem growth (μ : Measure S) (U : Bool → S → S) (B : Set S) (read : S → Bool)
    (pres : ∀ b, MeasurePreserving (U b) μ μ) (init : MeasurableSet B)
    (n : ℕ) (ok : exactRelay U B read n) :
    MeasurableSet (pool U B n) ∧ μ (pool U B n) = 2^n * μ B := by
  induction n with
  | zero => simp [pool,init]
  | succ k ih =>
    obtain ⟨m,v⟩ := ih (fun j hj => ok j (by omega))
    have d : Disjoint (U false ⁻¹' pool U B k) (U true ⁻¹' pool U B k) := by
      apply Set.disjoint_left.mpr
      intro x l r
      exact Bool.false_ne_true ((ok k k.lt_succ_self false x l).symm.trans
        (ok k k.lt_succ_self true x r))
    have a (b : Bool) := m.preimage (pres b).measurable
    rw [pool]
    refine ⟨(a false).union (a true),?_⟩
    rw [measure_union d (a true),(pres false).measure_preimage m.nullMeasurableSet,
      (pres true).measure_preimage m.nullMeasurableSet,v,pow_succ]
    ring

theorem volumeBound (μ : Measure S) [IsProbabilityMeasure μ]
    (U : Bool → S → S) (B : Set S) (read : S → Bool)
    (pres : ∀ b, MeasurePreserving (U b) μ μ) (init : MeasurableSet B)
    (n : ℕ) (ok : exactRelay U B read n) :
    (2:ℝ)^n * (μ B).toReal ≤ 1 := by
  have h := measure_mono (μ:=μ) (Set.subset_univ (pool U B n))
  rw [(growth μ U B read pres init n ok).2,measure_univ] at h
  simpa [ENNReal.toReal_mul,ENNReal.toReal_pow] using ENNReal.toReal_mono ENNReal.one_ne_top h

theorem nullPreparation (μ : Measure S) [IsProbabilityMeasure μ]
    (U : Bool → S → S) (B : Set S) (read : S → Bool)
    (pres : ∀ b, MeasurePreserving (U b) μ μ) (init : MeasurableSet B)
    (ok : ∀ n, exactRelay U B read n) : μ B = 0 := by
  by_contra h
  have p := ENNReal.toReal_pos h (measure_ne_top μ B)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/(μ B).toReal) (by norm_num : (1:ℝ) < 2)
  exact (not_lt_of_ge (volumeBound μ U B read pres init n (ok n))) ((div_lt_iff₀ p).mp hn)
end
end DeepThought.HiddenDynamics
