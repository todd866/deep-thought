import Mathlib
namespace DeepThought.BlankDensity
open MeasureTheory Finset
open scoped Classical
noncomputable section
variable {X M : Type} (F : X → X) (U : X → Equiv.Perm M) (b : M) (A : Set X) (q : ℝ)

def step (z : X × M) := (F z.1,U z.1 z.2)
def mark (z : X × M) : ℝ := if z.1 ∈ A ∧ z.2 = b then 1 else 0

def loss : ℕ → X × M → ℝ
  | 0,_ => 0
  | t+1,z => max 0 (q - mark b A z + loss t (step F U z))

theorem nonneg (t : ℕ) (z : X × M) : 0 ≤ loss F U b A q t z := by
  cases t <;> simp [loss]

theorem mono (t : ℕ) (z : X × M) :
    loss F U b A q t z ≤ loss F U b A q (t+1) z := by
  induction t generalizing z with
  | zero => exact nonneg F U b A q 1 z
  | succ t ih =>
    rw [loss]; conv_rhs => rw [loss]
    exact max_le_max le_rfl (add_le_add_right (ih _) _)

def visits (z : X × M) (n : ℕ) :=
  ∑ i ∈ range n, mark b A ((step F U)^[i] z)

theorem witness (H : ℕ) (z : X × M) {n : ℕ} (hn : n ≤ H) :
    n*q - visits F U b A z n ≤ loss F U b A q H z := by
  induction H generalizing n z with
  | zero => have : n = 0 := by omega
            simp [this,loss,visits]
  | succ H ih =>
    cases n with
    | zero => simpa [visits] using nonneg F U b A q (H+1) z
    | succ n =>
      have e : visits F U b A z (n+1) = visits F U b A (step F U z) n + mark b A z := by
        unfold visits
        rw [sum_range_succ']
        simp [Function.iterate_succ_apply]
      rw [e,loss]
      apply le_max_of_le_right
      push_cast
      linarith [ih (step F U z) (n := n) (by omega)]

def total [Fintype M] (H : ℕ) (x : X) := ∑ m : M, loss F U b A q H (x,m)

theorem charge [Fintype M] (hq : 0 ≤ q) (H : ℕ) (B : Set X)
    (sub : ∀ x ∈ B, x ∈ A ∧ ∃ n ≤ H, visits F U b A (x,b) n < n*q) (x : X) :
    B.indicator (fun _ => (1:ℝ)) x + total F U b A q H x ≤
    Fintype.card M * q + total F U b A q H (F x) := by
  have each (m : M) : (if m = b then B.indicator (fun _ => (1:ℝ)) x else 0) +
      loss F U b A q H (x,m) ≤ q + loss F U b A q H (F x,U x m) := by
    have r := nonneg F U b A q H (F x,U x m)
    have h := mono F U b A q H (x,m)
    conv_rhs at h => rw [loss]
    by_cases e : m = b ∧ x ∈ B
    · obtain ⟨rfl,hx⟩ := e
      obtain ⟨a,n,hn,l⟩ := sub x hx
      have pos := lt_of_lt_of_le (sub_pos.mpr l) (witness F U m A q H (x,m) hn)
      simp [mark,a,step] at h
      simp [hx]
      rcases h with w|w <;> linarith
    · have z : (if m = b then B.indicator (fun _ => (1:ℝ)) x else 0) = 0 := by
        split_ifs with eq
        · exact Set.indicator_of_notMem (fun a => e ⟨eq,a⟩) _
        · rfl
      rw [z,zero_add]
      have w : 0 ≤ mark b A (x,m) := by unfold mark; split <;> norm_num
      simp only [step] at h
      exact h.trans (max_le (by linarith) (by linarith))
  have c := sum_le_sum (s := univ) fun m _ => each m
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul] at c
  rw [Equiv.sum_comp (U x) (fun m => loss F U b A q H (F x,m))] at c
  exact c

variable [Fintype M] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem bound (hq : 0 ≤ q) (pres : MeasurePreserving F μ μ)
    (H : ℕ) (B : Set X) (meas : MeasurableSet B)
    (sub : ∀ x ∈ B, x ∈ A ∧ ∃ n ≤ H, visits F U b A (x,b) n < n*q)
    (integ : Integrable (total F U b A q H) μ) :
    μ.real B ≤ Fintype.card M * q := by
  let V := total F U b A q H
  have i : Integrable (fun x => V (F x)) μ := by
    have vi : Integrable V (Measure.map F μ) := by rw [pres.map_eq]; exact integ
    exact (integrable_map_measure vi.aestronglyMeasurable pres.measurable.aemeasurable).mp vi
  have same : (∫ x, V (F x) ∂μ) = ∫ x, V x ∂μ := by
    have a := integral_map pres.measurable.aemeasurable
      (show AEStronglyMeasurable V (Measure.map F μ) by
        rw [pres.map_eq]; exact integ.aestronglyMeasurable)
    rw [pres.map_eq] at a
    exact a.symm
  have a : Integrable (B.indicator fun _ => (1:ℝ)) μ := (integrable_const _).indicator meas
  have c := integral_mono (a.add integ) ((integrable_const _).add i)
    (charge F U b A q hq H B sub)
  simp only [Pi.add_apply] at c
  rw [integral_add a integ,integral_add (integrable_const _) i,same,
    integral_indicator meas,setIntegral_const,integral_const] at c
  simpa [V,measureReal_def] using c

def sparse (H : ℕ) : Set X :=
  {x | x ∈ A ∧ ∃ n ≤ H, visits F U b A (x,b) n < n*q}

theorem anytime (hq : 0 ≤ q) (pres : MeasurePreserving F μ μ)
    (meas : ∀ H, MeasurableSet (sparse F U b A q H))
    (integ : ∀ H, Integrable (total F U b A q H) μ) :
    μ.real {x | x ∈ A ∧ ∃ n : ℕ, visits F U b A (x,b) n < n*q} ≤ Fintype.card M * q := by
  have mon : Monotone (sparse F U b A q) := by
    intro i j le x hx
    obtain ⟨a,n,hn,l⟩ := hx
    exact ⟨a,n,hn.trans le,l⟩
  have eq : {x | x ∈ A ∧ ∃ n : ℕ, visits F U b A (x,b) n < n*q} =
      ⋃ H, sparse F U b A q H := by
    ext x
    constructor
    · rintro ⟨a,n,l⟩
      exact Set.mem_iUnion.mpr ⟨n,a,n,le_rfl,l⟩
    · intro h
      obtain ⟨_,a,n,_,l⟩ := Set.mem_iUnion.mp h
      exact ⟨a,n,l⟩
  rw [eq,← ENNReal.ofReal_le_ofReal_iff (by positivity),ofReal_measureReal,
    Monotone.measure_iUnion mon]
  apply iSup_le
  intro H
  have h := ENNReal.ofReal_le_ofReal (bound F U b A q hq pres H _ (meas H)
    (fun _ h => h) (integ H))
  rwa [ofReal_measureReal] at h
end
end DeepThought.BlankDensity
