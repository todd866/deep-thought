import Mathlib

namespace DeepThought.RecordCapacity
noncomputable section

def size : ℕ → ℕ
  | 0 => 1
  | n+1 => 2*size n + 1

theorem closedForm (n : ℕ) : size n + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [size,pow_succ _ (n+1),← ih]; omega

theorem oddSize (n : ℕ) : ∃ k, size n = 2*k+1 := by
  cases n with
  | zero => exact ⟨0,rfl⟩
  | succ n => exact ⟨size n,rfl⟩

def digit (b : Bool) : ℕ := if b then 2 else 1
def code : List Bool → ℕ
  | [] => 0
  | b :: w => 2 * code w + digit b

theorem distinct : Function.Injective code := by
  intro x
  induction x with
  | nil =>
    rintro (_|⟨b,w⟩) h
    · rfl
    · cases b <;> simp [code,digit] at h
  | cons b w ih =>
    rintro (_|⟨c,v⟩) h
    · cases b <;> simp [code,digit] at h
    · cases b <;> cases c <;> simp [code,digit] at h ⊢ <;> first | omega | exact ih (by omega)

theorem fits (n : ℕ) (w : List Bool) : code w < size n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => simp [code,size]
    | cons b w => cases b <;> simp [code,size,digit]
  | succ n ih =>
    cases w with
    | nil => simp [code,size]
    | cons b w =>
      have := ih w
      cases b <;> simp [code,size,digit] <;> omega

theorem fill (n i : ℕ) (hi : i < size n) : ∃ w, w.length ≤ n ∧ code w = i := by
  induction n generalizing i with
  | zero =>
    rw [size] at hi
    exact ⟨[],le_rfl,by rw [code]; omega⟩
  | succ n ih =>
    rw [size] at hi
    by_cases h : i = 0
    · exact ⟨[],by simp,h.symm⟩
    obtain ⟨w,hw,e⟩ := ih ((i-1)/2) (by omega)
    by_cases p : i%2 = 0
    · exact ⟨true::w,by simp [hw],by simp [code,digit]; omega⟩
    · exact ⟨false::w,by simp [hw],by simp [code,digit]; omega⟩

abbrev Cell (n : ℕ) := Fin (size n)

def write {n : ℕ} (b : Bool) (s : Cell n) : Cell n :=
  let u := 2*s.val + digit b
  ⟨if u < size n then u else if u < 2*size n then u-size n else 0,by
    obtain ⟨k,h⟩ := oddSize n
    split_ifs <;> omega⟩

theorem reversible (n : ℕ) (b : Bool) : Function.Bijective (write (n:=n) b) := by
  apply (Finite.injective_iff_bijective).mp
  intro x y h
  obtain ⟨k,hk⟩ := oddSize n
  have e := congrArg Fin.val h
  apply Fin.ext
  cases b <;> simp only [write,digit,ite_true,Bool.false_eq_true,ite_false] at e <;>
    split_ifs at e <;> omega

def start (n : ℕ) : Cell n := ⟨0,(fits n []).mpr (by simp)⟩
def run {n : ℕ} (w : List Bool) (s : Cell n) := w.foldr write s

theorem result (n : ℕ) (w : List Bool) (hw : w.length ≤ n) :
    (run w (start n)).val = code w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h := (fits n (b::w)).mpr hw
    rw [code] at h
    change (write b (run w (start n))).val = _
    simp only [write,ih (by simp at hw; omega),h,ite_true,code]

theorem lower {M B : Type} [Fintype M] [Fintype B] (n : ℕ)
    (init : B → M) (hi : Function.Injective init)
    (process : List Bool → M → M) (rev : ∀ w, Function.Injective (process w))
    (D : M → List Bool)
    (reads : ∀ w, w.length ≤ n → ∀ b, D (process w (init b)) = w) :
    size n * Fintype.card B ≤ Fintype.card M := by
  choose W len val using fun i : Cell n => fill n i.val i.isLt
  let F : Cell n × B → M := fun p => process (W p.1) (init p.2)
  have inj : Function.Injective F := by
    rintro ⟨i,b⟩ ⟨j,c⟩ e
    change process (W i) (init b) = process (W j) (init c) at e
    have a := congrArg D e
    rw [reads _ (len i),reads _ (len j)] at a
    have q : i = j := Fin.ext ((val i).symm.trans ((congrArg code a).trans (val j)))
    subst j
    exact Prod.ext rfl (hi (rev _ e))
  simpa [Cell] using Fintype.card_le_of_injective F inj

def decode {n : ℕ} (s : Cell n) := Function.invFun code s.val

theorem optimal {B : Type} (n : ℕ) (w : List Bool) (hw : w.length ≤ n) (b : B) :
    let mem : Cell n × B := (run w (start n), b)
    decode mem.1 = w ∧ mem.2 = b := by
  simp only [decode,result n w hw]
  exact ⟨Function.leftInverse_invFun distinct _,trivial⟩

theorem historyPermutation (n : ℕ) (w : List Bool) :
    Function.Bijective (run (n:=n) w) := by
  induction w with
  | nil => exact Function.bijective_id
  | cons b w ih => exact (reversible n b).comp ih

open MeasureTheory
open scoped ENNReal
theorem preparation {M : Type} [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ]
    (n : ℕ) (process : List Bool → M → M)
    (preserves : ∀ w, MeasurePreserving (process w) μ μ)
    (D : M → List Bool) (meas : ∀ w, MeasurableSet {x | D x = w})
    (A : Set M) (reads : ∀ w, w.length ≤ n → ∀ x ∈ A, D (process w x) = w) :
    (size n : ℝ≥0∞) * μ A ≤ 1 := by
  classical
  choose W len val using fun i : Cell n => fill n i.val i.isLt
  let S := fun i => {x | D x = W i}
  have dis : Set.PairwiseDisjoint Set.univ S := by
    intro i _ j _ h
    apply Set.disjoint_left.mpr
    intro x hi hj
    have a : W i = W j := (show D x = W i from hi).symm.trans hj
    exact h (Fin.ext ((val i).symm.trans ((congrArg code a).trans (val j))))
  have le (i : Cell n) : μ A ≤ μ (S i) := by
    rw [← (preserves (W i)).measure_preimage (meas (W i)).nullMeasurableSet]
    exact measure_mono fun x hx => reads _ (len i) x hx
  calc
    _ = ∑ _i : Cell n, μ A := by simp [Cell]
    _ ≤ ∑ i : Cell n, μ (S i) := Finset.sum_le_sum fun i _ => le i
    _ = μ (⋃ i, S i) := by
      symm
      rw [measure_iUnion (fun i j h => dis (Set.mem_univ i) (Set.mem_univ j) h)
        (fun i => meas (W i)),tsum_fintype]
    _ ≤ 1 := prob_le_one

theorem unlimited {M : Type} [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ]
    (process : List Bool → M → M)
    (preserves : ∀ w, MeasurePreserving (process w) μ μ)
    (D : M → List Bool) (meas : ∀ w, MeasurableSet {x | D x = w})
    (A : Set M) (reads : ∀ w, ∀ x ∈ A, D (process w x) = w) :
    μ A = 0 := by
  by_contra h
  have p := ENNReal.toReal_pos h (measure_ne_top μ A)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/(μ A).toReal)
  have big : n ≤ size n := by
    clear hn
    induction n with
    | zero => omega
    | succ n ih => rw [size]; omega
  have b := preparation n process preserves D meas A (fun w _ => reads w)
  have q := ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) b
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one] at q
  have v : (n : ℝ) ≤ (size n : ℝ) := by exact_mod_cast big
  exact (not_lt_of_ge q) ((div_lt_iff₀ p).mp (hn.trans_le v))

end
end DeepThought.RecordCapacity
