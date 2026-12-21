import RingRotor
namespace DeepThought.RingCriterion
open DeepThought.RingRelax DeepThought.RingSparse DeepThought.RingRotor
noncomputable section

def err (x : Profile) (t : ℕ) : Profile := fun i =>
  (t:ℝ)*x i - (orbit x t).angle i

theorem zeroErr (x : Profile) (i : ℕ) : err x 0 i = 0 := by simp [err,orbit]

theorem addErr (x : Profile) (t i : ℕ) :
    err x (t+1) i = err x t i + flow x (t+1) i := by
  unfold err
  rw [increment,Nat.cast_succ]
  ring

theorem recurrence (x : Profile) (t i : ℕ) :
    err x (t+1) i = step x i + step (err x t) i := by
  induction t generalizing i with
  | zero => simp [addErr,step,zeroErr,flow]
  | succ t ih =>
    rw [addErr,ih i,show flow x (t+1+1) = step (flow x (t+1)) from rfl]
    simp only [step,addErr]
    ring

theorem boundary (x : Profile) (m : ℕ) :
    total m (step x) = total m x + (x m - x 0)/2 := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    simp only [total,Finset.sum_range_succ,step] at *
    linarith

theorem budget (f : Profile) (B : ℝ) (h : ∀ i, |f i| ≤ B) (m : ℕ) :
    |total m f| ≤ m*B := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    unfold total at *
    rw [Finset.sum_range_succ,Nat.cast_succ,abs_le]
    constructor <;> linarith [abs_le.mp ih,abs_le.mp (h m)]

theorem rectangle (x : Profile) (B : ℝ) (h : ∀ t i, |err x t i| ≤ B) (m t : ℕ) :
    |total m (err x t) - t*total m (step x)| ≤ t*B := by
  induction t with
  | zero => simp [total,zeroErr]
  | succ t ih =>
    have r : total m (err x (t+1)) = total m (step x) + total m (step (err x t)) := by
      unfold total
      simp only [recurrence,Finset.sum_add_distrib]
    rw [r,boundary (err x t),Nat.cast_succ,abs_le]
    constructor <;> linarith [abs_le.mp ih,abs_le.mp (h t m),abs_le.mp (h t 0)]

theorem necessary (x : Profile) (B : ℝ) (h : ∀ t i, |err x t i| ≤ B) (m : ℕ) :
    |total m (step x)| ≤ B := by
  by_contra! bad
  obtain ⟨t,ht⟩ := exists_nat_gt ((m*B)/(|total m (step x)|-B))
  have big := (div_lt_iff₀ (sub_pos.mpr bad)).mp ht
  rw [mul_sub,← abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t),← abs_mul] at big
  have a := abs_le.mp (rectangle x B h m t)
  have b := abs_le.mp (budget _ B (h t) m)
  rw [abs_of_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t)] at big
  cases le_total 0 ((t:ℝ)*total m (step x)) with
  | inl z => rw [abs_of_nonneg z] at big; linarith
  | inr z => rw [abs_of_nonpos z] at big; linarith

def potential (x : Profile) : Profile := fun i => -2*total i (step x)

theorem potentialLaw (x : Profile) (t i : ℕ) :
    err x t i = potential x i - flow (potential x) t i := by
  induction t generalizing i with
  | zero => simp [zeroErr,flow]
  | succ t ih =>
    rw [recurrence,flow]
    simp only [step,ih]
    have a : potential x (i+1) = potential x i - 2*step x i := by
      unfold potential total
      rw [Finset.sum_range_succ]
      ring
    unfold step at a
    rw [a]
    ring

theorem sufficient (x : Profile) (C : ℝ) (h : ∀ m, |total m (step x)| ≤ C) (t i : ℕ) :
    |err x t i| ≤ 4*C := by
  have b (n j : ℕ) : |flow (potential x) n j| ≤ 2*C := by
    induction n generalizing j with
    | zero =>
      simp only [flow,potential,abs_le]
      constructor <;> linarith [abs_le.mp (h j)]
    | succ n ih =>
      rw [flow,step,abs_le]
      constructor <;> linarith [abs_le.mp (ih j),abs_le.mp (ih (j+1))]
  rw [potentialLaw,abs_le]
  have a := b 0 i
  rw [flow] at a
  constructor <;> linarith [abs_le.mp a,abs_le.mp (b t i)]

theorem criterion (x : Profile) :
    (∃ B : ℝ, ∀ t i, |err x t i| ≤ B) ↔
    (∃ C : ℝ, ∀ m, |total m (step x)| ≤ C) := by
  constructor
  · rintro ⟨B,h⟩
    exact ⟨B,necessary x B h⟩
  · rintro ⟨C,h⟩
    exact ⟨4*C,sufficient x C h⟩

def pair (x : Profile) (a b : ℕ) : Profile := fun i => x (a+i) - x (b+i)
def block (x : Profile) (a m : ℕ) := ∑ i ∈ Finset.range m, step x (a+i)

theorem pairStep (x : Profile) (a b i : ℕ) :
    step (pair x a b) i = step x (a+i) - step x (b+i) := by
  simp only [pair,step,Nat.add_assoc]
  ring

theorem pairBlock (x : Profile) (a b m : ℕ) :
    total m (step (pair x a b)) = block x a m - block x b m := by
  simp only [total,block,pairStep,Finset.sum_sub_distrib]

theorem pairErr (x : Profile) (a b t i : ℕ) :
    err (pair x a b) t i = err x t (a+i) - err x t (b+i) := by
  induction t generalizing i with
  | zero => simp [zeroErr]
  | succ t ih =>
    rw [recurrence,recurrence x,recurrence x t (b+i),pairStep]
    simp only [step,ih,Nat.add_assoc]
    ring

theorem relative (x : Profile) :
    (∃ B : ℝ, ∀ t a b, |err x t a - err x t b| ≤ B) ↔
    (∃ C : ℝ, ∀ a b m, |block x a m - block x b m| ≤ C) := by
  constructor
  · rintro ⟨B,h⟩
    refine ⟨B,fun a b m => ?_⟩
    rw [← pairBlock]
    apply necessary
    intro t i
    rw [pairErr]
    exact h t _ _
  · rintro ⟨C,h⟩
    refine ⟨4*C,fun t a b => ?_⟩
    have q := sufficient (pair x a b) C (by intro m; rw [pairBlock]; exact h a b m) t 0
    simpa only [pairErr,Nat.add_zero] using q

theorem common (x : Profile) (c : ℝ) (t i : ℕ) :
    err (fun j => x j + c) t i = err x t i + t*c := by
  induction t generalizing i with
  | zero => simp [zeroErr]
  | succ t ih =>
    rw [recurrence,recurrence x,Nat.cast_succ]
    simp only [step,ih]
    ring

def ramp (i : ℕ) := Real.sqrt ((i:ℝ)+1) - Real.sqrt i

theorem rampBound (i : ℕ) : 0 ≤ ramp i ∧ ramp i ≤ 1 := by
  unfold ramp
  constructor
  · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  · have h := Real.sq_sqrt (show (0:ℝ) ≤ i by positivity)
    have q := Real.sq_sqrt (show (0:ℝ) ≤ i+1 by positivity)
    nlinarith [Real.sqrt_nonneg (i:ℝ)]

theorem rampSum (m : ℕ) : total m ramp = Real.sqrt m := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    unfold total at *
    rw [Finset.sum_range_succ,ih,ramp,Nat.cast_succ]
    ring

theorem rampBreaks : ¬ ∃ B : ℝ, ∀ t a b, |err ramp t a - err ramp t b| ≤ B := by
  rw [relative]
  rintro ⟨C,h⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C+4)
  let m := n^2
  have a : block ramp 0 m = total m (step ramp) := by simp [block,total]
  have b : total (m+m) (step ramp) = total m (step ramp) + block ramp m m := by
    simp only [total,block,Finset.sum_range_add]
  have u := (abs_le.mp (h 0 m m)).2
  rw [a] at u
  rw [boundary,rampSum,boundary,rampSum] at b
  rw [boundary,rampSum] at u
  have s : Real.sqrt (m:ℝ) = n := by
    simp [m,Real.sqrt_sq (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have p : Real.sqrt ((↑(m+m)):ℝ) ≤ 3/2*(n:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · unfold m
      push_cast
      nlinarith [sq_nonneg (n:ℝ)]
  linarith [rampBound 0,rampBound m,rampBound (m+m)]

end
end DeepThought.RingCriterion
