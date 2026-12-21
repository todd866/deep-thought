import Mathlib
namespace DeepThought.ClockStarts
open MeasureTheory Finset
open scoped Classical
noncomputable section

variable {X : Type*} (F : X → X) (C : X → ℕ) (N e : ℕ)
def good : Set X := {x | ∀ i ≤ N, C (F^[i] x) ≤ i+e ∧ i ≤ C (F^[i] x)+e}
def width := 2*e+1
def length := N+width e

theorem forbidden (x : X) (i j : ℕ) (a : F^[i] x ∈ good F C N e)
    (b : F^[j] x ∈ good F C N e) (l : i+width e ≤ j) (r : j ≤ i+N) : False := by
  have p := (a (j-i) (by unfold width at l; omega)).2
  have q := (b 0 (Nat.zero_le _)).1
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by unfold width at l; omega)] at p
  rw [Function.iterate_zero_apply] at q
  unfold width at l; omega

theorem packing (s : Finset ℕ) (bound : ∀ i ∈ s, i < length N e)
    (gap : ∀ i ∈ s, ∀ j ∈ s, i+width e ≤ j → j ≤ i+N → False)
    (h : width e ≤ N) : s.card ≤ width e := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  let a := s.min' hs
  have ha : a ∈ s := s.min'_mem hs
  have shape (i : ℕ) (hi : i ∈ s) :
      (a ≤ i ∧ i < a+width e) ∨ (a+N < i ∧ i < a+N+width e) := by
    have b := bound i hi
    unfold length at b
    have l : a ≤ i := s.min'_le i hi
    have p : ¬ (a+width e ≤ i ∧ i ≤ a+N) := fun z => gap a ha i hi z.1 z.2
    omega
  let index (i : ℕ) := if i ≤ a+N then i-a else i-a-N
  have le : s.card ≤ (range (width e)).card := by
    apply card_le_card_of_injOn index
    · intro i hi
      have := shape i hi
      apply Finset.mem_range.mpr
      unfold index; split <;> omega
    intro i hi j hj eq
    have u := shape i hi
    have v := shape j hj
    have p : ¬ (i+width e ≤ j ∧ j ≤ i+N) := fun z => gap i hi j hj z.1 z.2
    have q : ¬ (j+width e ≤ i ∧ i ≤ j+N) := fun z => gap j hj i hi z.1 z.2
    unfold index at eq
    split_ifs at eq <;> omega
  simpa using le

def hit (x : X) : ℝ := if x ∈ good F C N e then 1 else 0
def count (x : X) := ∑ i ∈ range (length N e), hit F C N e (F^[i] x)

theorem cap (h : width e ≤ N) (x : X) : count F C N e x ≤ width e := by
  let s := (range (length N e)).filter fun i => F^[i] x ∈ good F C N e
  have p : s.card ≤ width e := by
    apply packing N e s _ _ h
    · intro i hi; exact mem_range.mp (mem_filter.mp hi).1
    · intro i hi j hj; exact forbidden F C N e x i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
  unfold count hit
  rw [← sum_filter]
  simpa only [sum_const,nsmul_eq_mul,mul_one] using (show (s.card : ℝ) ≤ width e by exact_mod_cast p)

theorem slide (x : X) :
    count F C N e (F x) + hit F C N e x =
      count F C N e x + hit F C N e (F^[length N e] x) := by
  let f (i : ℕ) := hit F C N e (F^[i] x)
  have p := (sum_range_succ' f (length N e)).symm.trans (sum_range_succ f (length N e))
  simpa only [f,count,Function.iterate_succ_apply,Function.iterate_zero_apply] using p

theorem mismatch (h : width e ≤ N) (x : X) :
    |hit F C N e x - hit F C N e (F^[length N e] x)| ≤
      2*(width e : ℝ) - (count F C N e x + count F C N e (F x)) := by
  have p := slide F C N e x
  have q := cap F C N e h x
  have r := cap F C N e h (F x)
  rw [abs_le]
  constructor <;> linarith

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem average (pres : MeasurePreserving F μ μ) (meas : MeasurableSet (good F C N e)) :
    Integrable (count F C N e) μ ∧
    (∫ x, count F C N e x ∂μ) = length N e * μ.real (good F C N e) := by
  let A := good F C N e
  have m (i : ℕ) : MeasurableSet (F^[i] ⁻¹' A) := (pres.iterate i).measurable meas
  have f (i : ℕ) : Integrable (fun x => hit F C N e (F^[i] x)) μ :=
    (integrable_const (1:ℝ)).indicator (m i)
  have val (i : ℕ) : (∫ x, hit F C N e (F^[i] x) ∂μ) = μ.real A := by
    change (∫ x, (F^[i] ⁻¹' A).indicator (fun _ => (1:ℝ)) x ∂μ) = _
    rw [integral_indicator (m i),setIntegral_const]
    simp [measureReal_def,(pres.iterate i).measure_preimage meas.nullMeasurableSet,A]
  unfold count
  constructor
  · exact integrable_finsetSum _ (fun i _ => f i)
  rw [integral_finsetSum _ (fun i _ => f i)]
  simp [val,A]

theorem stationary (h : width e ≤ N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N e)) :
    length N e * μ.real (good F C N e) ≤ width e := by
  obtain ⟨i,q⟩ := average F C N e pres meas
  rw [← q]
  simpa using integral_mono i (integrable_const (width e : ℝ)) (cap F C N e h)

theorem stability (h : width e ≤ N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N e)) :
    (∫ x, |hit F C N e x - hit F C N e (F^[length N e] x)| ∂μ) ≤
      2*((width e : ℝ) - length N e * μ.real (good F C N e)) := by
  obtain ⟨i,q⟩ := average F C N e pres meas
  have each (n : ℕ) : Integrable (fun x => hit F C N e (F^[n] x)) μ :=
    (integrable_const (1:ℝ)).indicator ((pres.iterate n).measurable meas)
  have j : Integrable (fun x => count F C N e (F x)) μ := by
    unfold count
    apply integrable_finsetSum
    intro k _
    exact each (k+1)
  have same : (∫ x, count F C N e (F x) ∂μ) = ∫ x, count F C N e x ∂μ := by
    have a := integral_map pres.measurable.aemeasurable
      (show AEStronglyMeasurable (count F C N e) (Measure.map F μ) by
        rw [pres.map_eq]; exact i.aestronglyMeasurable)
    rw [pres.map_eq] at a
    exact a.symm
  have b := integral_mono ((each 0).sub (each (length N e))).abs
    ((integrable_const (2*(width e:ℝ))).sub (i.add j)) (mismatch F C N e h)
  simp only [Pi.sub_apply,Pi.add_apply,Function.iterate_zero_apply] at b
  have ij : Integrable (fun x => count F C N e x + count F C N e (F x)) μ := i.add j
  rw [integral_sub (integrable_const _) ij,integral_const,integral_add i j,same,q] at b
  simp at b
  linarith

theorem periodic (h : width e ≤ N) (pres : MeasurePreserving F μ μ)
    (meas : MeasurableSet (good F C N e))
    (sat : length N e * μ.real (good F C N e) = width e) :
    ∀ᵐ x ∂μ, hit F C N e x = hit F C N e (F^[length N e] x) := by
  have b := stability F C N e h pres meas
  rw [sat,sub_self,mul_zero] at b
  have each (n : ℕ) : Integrable (fun x => hit F C N e (F^[n] x)) μ :=
    (integrable_const (1:ℝ)).indicator ((pres.iterate n).measurable meas)
  have eq := le_antisymm b (integral_nonneg (fun _ => abs_nonneg _))
  have z := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) ((each 0).sub (each (length N e))).abs).mp eq
  filter_upwards [z] with x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

def rot (x : ZMod (length N e)) := x+1
def dial (x : ZMod (length N e)) := x.val-e

theorem reversible : Function.Bijective (rot N e) :=
  (Equiv.addRight (1 : ZMod (length N e))).bijective

theorem rotation (i : ℕ) (x : ZMod (length N e)) : (rot N e)^[i] x = x+i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply',ih]; simp [rot,add_assoc]

theorem sharp (x : ZMod (length N e)) :
    x ∈ good (rot N e) (dial N e) N e ↔ x.val < width e := by
  constructor
  · intro q
    have b := (q 0 (by omega)).1
    rw [Function.iterate_zero_apply] at b
    unfold dial at b; unfold width; omega
  intro l i hi
  have : NeZero (length N e) := ⟨by unfold length width; omega⟩
  have eq : x + (i : ZMod (length N e)) = ((x.val + i : ℕ) : ZMod (length N e)) := by simp
  rw [rotation,eq]
  unfold dial
  have lt : x.val + i < length N e := by
    exact (Nat.add_lt_add_of_lt_of_le l hi).trans_eq (Nat.add_comm _ _)
  rw [ZMod.val_natCast_of_lt lt]
  unfold width at l; omega

omit [MeasurableSpace X] in
theorem short (h : N < width e) (x : X) : x ∈ good F (fun _ => e) N e := by
  intro i hi
  change e ≤ i+e ∧ i ≤ e+e
  unfold width at h; omega
end
end DeepThought.ClockStarts
