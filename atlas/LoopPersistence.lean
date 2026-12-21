import LoopMemory
namespace DeepThought.LoopPersistence
open DeepThought.LoopMemory

-- Conditional on its flip rule, a uniform initial bit stays uniform.
def phase (initial rule : Bool) : Nat → Bool
  | 0 => initial
  | n+1 => phase initial rule n ^^ rule

theorem complement (rule : Bool) (n : Nat) :
    phase true rule n = !(phase false rule n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [phase,phase,ih]
    cases phase false rule n <;> cases rule <;> rfl

def count (x y u v : Bool) := if x = u ∧ y = v then 1 else 0
def pairs (rule : Bool) (n : Nat) (u v : Bool) :=
  count (phase false rule n) (phase false rule (n+1)) u v +
  count (phase true rule n) (phase true rule (n+1)) u v

theorem adjacent (n : Nat) (u v : Bool) :
    9*pairs false n u v + pairs true n u v = if u = v then 9 else 1 := by
  unfold pairs
  simp only [phase,complement]
  cases phase false true n <;> cases phase false false n <;>
    cases u <;> cases v <;> decide

-- Counts of stored separate routes with agreement and conflict respectively,
-- divided by two. The common denominator is 354.
theorem initial :
    (trained 8 1 2).a = 236 ∧ (trained 8 1 2).b = 108 ∧
    total (trained 8 1 2) = 708 := by decide +kernel

def faded : Nat → Rat
  | 0 => 1
  | n+1 => 4*faded n/5

def fixedRule (n : Nat) : Rat := if phase false true n then 4/5 else 1

theorem propagation (n : Nat) :
    let a := (43 + 16*faded n)/177
    let b := (43 - 16*faded n)/177
    (9*a+b)/10 = (43 + 16*faded (n+1))/177 ∧
    (a+9*b)/10 = (43 - 16*faded (n+1))/177 := by
  dsimp only
  rw [faded]
  constructor <;> grind

def gain (D B c : Rat) := D*c-B
def score (D B : Rat) (c : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => score D B c n + gain D B (c (n+1))

def Bounds (D B : Rat) :=
  137070/1000000 ≤ D ∧ D ≤ 137071/1000000 ∧
  31594/1000000 ≤ B ∧ B ≤ 31595/1000000

theorem decreases (n : Nat) : 0 < faded n ∧ faded (n+1) < faded n := by
  rw [faded]
  have h : 0 < faded n := by
    induction n with
    | zero => rw [faded]; decide
    | succ n ih => rw [faded]; grind
  exact ⟨h,by grind⟩

theorem peak (D B : Rat) (h : Bounds D B) (n : Nat) :
    0 < gain D B (faded n) ↔ n ≤ 6 := by
  obtain ⟨l,u,a,b⟩ := h
  have mono (i j : Nat) (le : i ≤ j) : faded j ≤ faded i := by
    induction j with
    | zero => have : i = 0 := by omega
              rw [this]; grind
    | succ j ih =>
      by_cases e : i = j+1
      · rw [e]; grind
      have := ih (by omega)
      have := (decreases j).2
      grind
  have v : faded 6 = 4096/15625 := by decide +kernel
  have w : faded 7 = 16384/78125 := by decide +kernel
  unfold gain
  by_cases e : n ≤ 6
  · have t := Rat.mul_le_mul_of_nonneg_left (mono n 6 e) (show 0 ≤ D by grind)
    rw [v] at t
    grind
  · have t := Rat.mul_le_mul_of_nonneg_left (mono 7 n (by omega)) (show 0 ≤ D by grind)
    rw [w] at t
    grind

-- A decision at each lag can also skip using the record.
def optional (D B : Rat) (use : Nat → Bool) : Nat → Rat
  | 0 => 0
  | n+1 => optional D B use n + if use (n+1) then gain D B (faded (n+1)) else 0

theorem cap (D B : Rat) (h : Bounds D B) (use : Nat → Bool) (n : Nat) :
    optional D B use n ≤ score D B faded (min n 6) := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    rw [optional]
    have e := peak D B h (n+1)
    by_cases low : n+1 ≤ 6
    · rw [show min (n+1) 6 = n+1 by omega,score]
      rw [show min n 6 = n by omega] at ih
      have := e.mpr low
      cases use (n+1) <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> grind
    · rw [show min (n+1) 6 = min n 6 by omega]
      have := mt e.mp low
      cases use (n+1) <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> grind

theorem six (D B : Rat) (h : Bounds D B) :
    2149/10000 < score D B faded 6 ∧ score D B faded 6 < 215/1000 := by
  obtain ⟨l,u,a,b⟩ := h
  simp only [score,faded,gain]
  constructor <;> grind

theorem eight (D B : Rat) (h : Bounds D B) :
    score D B fixedRule 7 < 693/1000 ∧ 734/1000 < score D B fixedRule 8 := by
  obtain ⟨l,u,a,b⟩ := h
  simp [score,fixedRule,phase,gain]
  constructor <;> grind

theorem allSchedules (D B : Rat) (h : Bounds D B) (use : Nat → Bool) (n : Nat) :
    optional D B use n < 215/1000 := by
  have mono (j : Nat) (hj : j ≤ 6) (m : Nat) (hm : m ≤ j) :
      score D B faded m ≤ score D B faded j := by
    induction j with
    | zero => rw [show m = 0 by omega]; exact Rat.le_refl
    | succ j ih =>
      by_cases e : m = j+1
      · rw [e]; exact Rat.le_refl
      have u := ih (by omega) (by omega)
      have v := (peak D B h (j+1)).mpr hj
      rw [score]
      grind
  have x := cap D B h use n
  have y := mono 6 (by decide) (min n 6) (by omega)
  have z := (six D B h).2
  grind

theorem cyclePair (D B : Rat) (n : Nat) :
    score D B fixedRule (n+2) = score D B fixedRule n + 9*D/5 - 2*B := by
  rw [score,score]
  unfold gain fixedRule
  simp only [phase]
  by_cases e : phase false true n = true <;> simp [e] <;> grind
end DeepThought.LoopPersistence
