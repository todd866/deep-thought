import Mathlib
namespace DeepThought.RelayErrors
open MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (words n).image (List.cons false) ∪ (words n).image (List.cons true)

theorem split (n : ℕ) (f : List Bool → ℝ≥0∞) :
    ∑ w ∈ words (n+1), f w =
      ∑ w ∈ words n, (f (false :: w) + f (true :: w)) := by
  have d : Disjoint ((words n).image (List.cons false)) ((words n).image (List.cons true)) := by
    apply disjoint_left.mpr
    intro w a b
    obtain ⟨u,_,rfl⟩ := mem_image.mp a
    simp at b
  rw [words,sum_union d,sum_image (by intro a _ b _ h; simpa using h),
      sum_image (by intro a _ b _ h; simpa using h),sum_add_distrib]

theorem length (n : ℕ) (w : List Bool) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

theorem size (n : ℕ) : (words n).card = 2^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have h := split n (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one,ih] at h
    rw [pow_succ]
    exact_mod_cast h

variable {S : Type} [MeasurableSpace S]
variable (F : Bool → S → S) (read : S → Bool)

/-- Successive post-command mismatches in chronological order. -/
def errors (x : S) : List Bool → List Bool
  | [] => []
  | b :: w => xor b (read (F b x)) :: errors (F b x) w

def finish (x : S) : List Bool → S
  | [] => x
  | b :: w => finish (F b x) w

def event (w e : List Bool) (E : Set S) := {x | errors F read x w = e ∧ finish F x w ∈ E}

theorem peel (b d : Bool) (w e : List Bool) (E : Set S) :
    event F read (b::w) (d::e) E =
      F b ⁻¹' ({x | xor b (read x) = d} ∩ event F read w e E) := by
  ext x; simp [event,errors,finish,and_assoc]

variable (μ : Measure S) (pres : ∀ b, MeasurePreserving (F b) μ μ)
    (sensor : ∀ b, MeasurableSet {x | read x = b})
include pres sensor

theorem measurable (w e : List Bool) {E : Set S} (hE : MeasurableSet E) :
    MeasurableSet (event F read w e E) := by
  induction w generalizing e with
  | nil => cases e <;> simp [event,errors,finish,hE]
  | cons b w ih =>
    cases e with
    | nil => simp [event,errors]
    | cons d e =>
      rw [peel]
      apply MeasurableSet.preimage _ (pres b).measurable
      apply MeasurableSet.inter _ (ih e)
      have a : {x | xor b (read x) = d} = {x | read x = xor b d} := by
        ext x; cases b <;> cases d <;> simp
      rw [a]; exact sensor _

/-- Without conditioning the initial preparation, every error string
has the same total weight, even after restricting the final state. -/
theorem uniform (e : List Bool) {E : Set S} (hE : MeasurableSet E) :
    ∑ w ∈ words e.length, μ (event F read w e E) = μ E := by
  induction e with
  | nil => simp [words,event,errors,finish]
  | cons d e ih =>
    rw [List.length_cons,split,← ih]
    apply sum_congr rfl
    intro w _
    let A (b : Bool) := {x | xor b (read x) = d} ∩ event F read w e E
    have m (b : Bool) : MeasurableSet (A b) := by
      have a : {x | xor b (read x) = d} = {x | read x = xor b d} := by
        ext x; cases b <;> cases d <;> simp
      unfold A; rw [a]
      exact (sensor _).inter (measurable F read μ pres sensor w e hE)
    have dis : Disjoint (A false) (A true) := by
      apply Set.disjoint_left.mpr
      intro x h k
      have a := h.1
      have b := k.1
      simp only [Set.mem_setOf_eq] at a b
      cases r : read x <;> simp [r] at a b <;> grind
    have u : A false ∪ A true = event F read w e E := by
      ext x; cases r : read x <;> cases d <;> simp [A,r]
    rw [peel,peel,(pres false).measure_preimage (m false).nullMeasurableSet,
      (pres true).measure_preimage (m true).nullMeasurableSet,
      ← measure_union dis (m true),u]

def mass (B : Set S) (n : ℕ) (allowed : Finset (List Bool)) :=
  ∑ e ∈ allowed, ∑ w ∈ words n, μ (B ∩ event F read w e Set.univ)

theorem budget [IsProbabilityMeasure μ] (B : Set S) (n : ℕ)
    (allowed : Finset (List Bool)) (ok : allowed ⊆ words n) :
    mass F read μ B n allowed ≤ allowed.card := by
  unfold mass
  calc
    _ ≤ ∑ e ∈ allowed, ∑ w ∈ words n, μ (event F read w e Set.univ) := by
      apply sum_le_sum; intro e _
      apply sum_le_sum; intro w _
      exact measure_mono Set.inter_subset_right
    _ = ∑ _e ∈ allowed, (1 : ℝ≥0∞) := by
      apply sum_congr rfl; intro e h
      rw [← (length n e).mp (ok h),uniform F read μ pres sensor e MeasurableSet.univ,measure_univ]
    _ = _ := by simp

theorem prepareLimit [IsProbabilityMeasure μ] (B : Set S) (n : ℕ)
    (allowed : Finset (List Bool)) (ok : allowed ⊆ words n)
    (p : ℝ≥0∞) (success : p * μ B * 2^n ≤ mass F read μ B n allowed) :
    p * μ B * 2^n ≤ allowed.card :=
  success.trans (budget F read μ pres sensor B n allowed ok)

omit pres sensor in
theorem patterns (n : ℕ) (allow : List Bool → Prop) :
    (words n).filter allow ⊆ words n := filter_subset _ _

/-- Fixed-length circular tape presented as a list, oldest cell first. -/
def turn (b : Bool) : List Bool → List Bool
  | [] => []
  | x :: xs => xs ++ [xor b x]

def rewind (b : Bool) (x : List Bool) := (turn b x.reverse).reverse

omit pres sensor in
theorem reversible (b : Bool) : Function.Bijective (turn b) := by
  have l : Function.LeftInverse (rewind b) (turn b) := by
    intro x; cases x with
    | nil => rfl
    | cons a x => cases a <;> cases b <;> simp [rewind,turn]
  have r : Function.RightInverse (rewind b) (turn b) := by
    intro x
    have h := l x.reverse
    unfold rewind at *
    simpa using congrArg List.reverse h
  exact ⟨l.injective,r.surjective⟩

omit pres sensor in
theorem fixedLength (b : Bool) (x : List Bool) : (turn b x).length = x.length := by
  cases x <;> simp [turn]

def lastBit (x : List Bool) := x.reverse.headD false

omit pres sensor in
theorem errorTape (w x rest : List Bool) (len : x.length = w.length) :
    errors turn lastBit (x ++ rest) w = x := by
  induction w generalizing x rest with
  | nil => simp at len; subst x; rfl
  | cons b w ih =>
    cases x with
    | nil => simp at len
    | cons a x =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [errors,List.cons_append,turn,List.append_assoc,ih x (rest ++ [xor b a]) len]
      cases a <;> cases b <;> simp [lastBit]

omit pres sensor in
theorem sharp (n : ℕ) (allowed : Finset (List Bool)) (ok : allowed ⊆ words n)
    (w : List Bool) (hw : w ∈ words n) :
    ((words n).filter fun x => errors turn lastBit x w ∈ allowed) = allowed := by
  ext x
  rw [mem_filter]
  by_cases h : x ∈ words n
  · have e := errorTape w x [] (((length n x).mp h).trans ((length n w).mp hw).symm)
    rw [List.append_nil] at e
    simp [e,h]
  exact iff_of_false (fun k => h k.1) (fun k => h (ok k))
end
end DeepThought.RelayErrors
