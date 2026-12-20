import Mathlib

namespace DeepThought.WindingBarrier
open Finset
noncomputable section
variable {m : ℕ}
abbrev Links (m : ℕ) := Fin (m+1) → ℝ
abbrev Wrap (m : ℕ) := Fin (m+1) → ℤ

def cost (x : Links m) (k : Wrap m) := ∑ i, (x i - (k i : ℝ))^2
def peak (m : ℕ) : ℝ := 1/4 + 1/(4*(m:ℝ))

theorem half (a : ℤ) : (1:ℝ)/4 ≤ (1/2-(a:ℝ))^2 := by
  by_cases h : a ≤ 0
  · have b : (a:ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith
  · have b : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    nlinarith

theorem boundary (hm : 0 < m) (x : Links m) (sum : ∑ i, x i = 1)
    (p : Fin (m+1)) (hit : x p = 1/2) (k : Wrap m) :
    peak m ≤ cost x k := by
  let s := univ.erase p
  have card : s.card = m := by simp [s]
  have rest : ∑ i ∈ s, x i = 1/2 := by
    have h := add_sum_erase univ x (mem_univ p)
    rw [sum,hit] at h
    unfold s
    linarith
  have b := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => x i - (k i : ℝ))
  simp only [one_mul, one_pow, sum_const, card, nsmul_eq_mul, mul_one, sum_sub_distrib, rest] at b
  have e := half (∑ i ∈ s, k i)
  push_cast at e
  have pos : (0:ℝ) < m := by positivity
  have r : 1/(4*(m:ℝ)) ≤ ∑ i ∈ s, (x i - (k i:ℝ))^2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [e.trans b]
  unfold peak cost
  rw [← add_sum_erase _ _ (mem_univ p),hit]
  exact add_le_add (half (k p)) r

def Unwinds (f : ℝ → Links m) : Prop :=
  (∀ i, ContinuousOn (fun t => f t i) (Set.Icc 0 1)) ∧
  (∀ t ∈ Set.Icc (0:ℝ) 1, ∑ i, f t i = 1) ∧
  (∀ i, f 0 i = 1 / ((m:ℝ)+1)) ∧
  (∃ z : Wrap m, ∀ i, f 1 i = z i)

theorem necessary (hm : 2 ≤ m) (f : ℝ → Links m) (h : Unwinds f) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∀ k : Wrap m, peak m ≤ cost (f t) k := by
  obtain ⟨cont,closed,start,z,finish⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, 1 ≤ z i := by
    by_contra! bad
    have b : ∑ i, f 1 i ≤ 0 := Finset.sum_nonpos fun i _ => by
      rw [finish]
      exact_mod_cast (show z i ≤ 0 by have := bad i; omega)
    rw [closed 1 (by simp)] at b
    norm_num at b
  have lo : f 0 i ≤ 1/2 := by
    rw [start,div_le_iff₀ (by positivity)]
    linarith [show (2:ℝ) ≤ m by exact_mod_cast hm]
  have up : 1/2 ≤ f 1 i := by rw [finish]; linarith [show (1:ℝ) ≤ z i by exact_mod_cast hi]
  obtain ⟨t,ht,hit⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) (cont i)
    (show (1:ℝ)/2 ∈ Set.Icc (f 0 i) (f 1 i) from ⟨lo,up⟩)
  exact ⟨t,ht,boundary (by omega) _ (closed t ht) i hit⟩

def share (m : ℕ) (t : ℝ) := (1-t)/((m:ℝ)+1)
def unwind (m : ℕ) (t : ℝ) : Links m :=
  Fin.cons (1 - m * share m t) (fun _ => share m t)
def adjust (m : ℕ) (a : ℤ) : Wrap m := Fin.cons a (fun _ => 0)

theorem valid (m : ℕ) : Unwinds (unwind m) := by
  refine ⟨?_,?_,?_,adjust m 1,?_⟩
  · intro i
    cases i using Fin.cases <;> simp [unwind,share] <;> fun_prop
  · intro t _
    rw [Fin.sum_univ_succ]
    simp [unwind]
  · intro i
    cases i using Fin.cases
    · simp [unwind,share]
      field_simp
      ring
    · simp [unwind,share]
  · intro i
    cases i using Fin.cases <;> simp [unwind,share,adjust]

theorem costFormula (m : ℕ) (t : ℝ) (a : ℤ) :
    cost (unwind m t) (adjust m a) =
      (1-m*share m t-(a:ℝ))^2 + m*(share m t)^2 := by
  unfold cost
  rw [Fin.sum_univ_succ]
  simp [unwind,adjust]

theorem attainable (hm : 2 ≤ m) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ k : Wrap m, cost (unwind m t) k ≤ peak m := by
  have a : (2:ℝ) ≤ m := by exact_mod_cast hm
  have pos : (0:ℝ) < m := by linarith
  let u := (m:ℝ)*share m t
  have lo : 0 ≤ u := mul_nonneg pos.le (div_nonneg (sub_nonneg.mpr ht.2) (by positivity))
  have hi : ((m:ℝ)+1)*u ≤ m := by
    unfold u share
    rw [mul_left_comm, mul_div_cancel₀ _ (by positivity : (m:ℝ)+1 ≠ 0)]
    nlinarith [ht.1]
  have scale (b : ℤ) : (m:ℝ) * cost (unwind m t) (adjust m b) =
      m*(1-u-(b:ℝ))^2 + u^2 := by rw [costFormula]; unfold u; ring
  have e : (m:ℝ) * peak m = ((m:ℝ)+1)/4 := by
    unfold peak
    field_simp
  by_cases h : u ≤ 1/2
  · refine ⟨adjust m 1, ?_⟩
    apply le_of_mul_le_mul_left _ pos
    rw [scale,e,Int.cast_one]
    have sq : u^2 ≤ 1/4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left sq pos.le]
  · refine ⟨adjust m 0, ?_⟩
    apply le_of_mul_le_mul_left _ pos
    rw [scale,e,Int.cast_zero]
    have q := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ u-1/2 by linarith)
      (show ((m:ℝ)+1)*u - m + (1-(m:ℝ))/2 ≤ 0 by linarith)
    linarith

theorem initial (m : ℕ) : cost (unwind m 0) 0 = 1/((m:ℝ)+1) := by
  have start := (valid m).2.2.1
  simp [cost,start]
  field_simp

theorem barrier (hm : 2 ≤ m) :
    peak m - cost (unwind m 0) 0 = ((m:ℝ)-1)^2/(4*m*(m+1:ℝ)) := by
  rw [initial]
  have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  unfold peak
  field_simp
  ring

def budgets (m : ℕ) : Set ℝ := {B | ∃ f : ℝ → Links m, Unwinds f ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ k, cost (f t) k ≤ B}

theorem minimax (hm : 2 ≤ m) : IsLeast (budgets m) (peak m) := by
  refine ⟨⟨unwind m, valid m, attainable hm⟩, ?_⟩
  rintro B ⟨f,h,low⟩
  obtain ⟨t,ht,b⟩ := necessary hm f h
  obtain ⟨k,hk⟩ := low t ht
  exact (b k).trans hk

theorem initialMinimum (hm : 2 ≤ m) (k : Wrap m) :
    cost (unwind m 0) 0 ≤ cost (unwind m 0) k := by
  apply sum_le_sum
  intro i _
  rw [(valid m).2.2.1 i]
  simp only [Pi.zero_apply, Int.cast_zero, sub_zero]
  have a : (2:ℝ) ≤ m := by exact_mod_cast hm
  have p : (0:ℝ) ≤ 1 / ((m:ℝ)+1) := by positivity
  have b : 1 / ((m:ℝ)+1) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  by_cases z : k i ≤ 0
  · have h : (k i : ℝ) ≤ 0 := by exact_mod_cast z
    nlinarith
  · have h : (1:ℝ) ≤ k i := by exact_mod_cast (show 1 ≤ k i by omega)
    nlinarith

/-- Excess above the optimum pays for nonuniformity on the other links. -/
theorem rigidity (hm : 0 < m) (x : Links m) (sum : ∑ i, x i = 1)
    (p : Fin (m+1)) (hit : x p = 1/2) (k : Wrap m) :
    let s := univ.erase p
    let y := fun i => x i - (k i:ℝ)
    let c := (∑ i ∈ s, y i) / m
    (∑ i ∈ s, (y i - c)^2) ≤ cost x k - peak m := by
  intro s y c
  have pos : (0:ℝ) < m := by positivity
  have card : s.card = m := by simp [s]
  have e : (∑ i ∈ s, (y i-c)^2) =
      (∑ i ∈ s, y i ^ 2) - (∑ i ∈ s, y i)^2 / m := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
      sum_const, card, nsmul_eq_mul]
    unfold c
    field_simp
    ring
  have r : ∑ i ∈ s, x i = 1/2 := by
    have h := add_sum_erase univ x (mem_univ p)
    rw [sum,hit] at h
    unfold s
    linarith
  have b : 1/4 ≤ (∑ i ∈ s, y i)^2 := by
    unfold y
    rw [sum_sub_distrib,r]
    simpa using half (∑ i ∈ s, k i)
  have d : 1/(4*(m:ℝ)) ≤ (∑ i ∈ s, y i)^2/m := by
    rw [show 1/(4*(m:ℝ)) = (1/4)/m by ring, div_le_div_iff_of_pos_right pos]
    exact b
  have t : cost x k = (1/2 - (k p:ℝ))^2 + ∑ i ∈ s, y i ^ 2 := by
    unfold cost
    rw [← add_sum_erase _ _ (mem_univ p),hit]
  rw [e,t]
  unfold peak
  linarith [half (k p)]

theorem coordinated (hm : 0 < m) (x : Links m) (sum : ∑ i, x i = 1)
    (p : Fin (m+1)) (hit : x p = 1/2) (k : Wrap m) (low : cost x k ≤ peak m) :
    ∀ i j, i ≠ p → j ≠ p → x i - (k i:ℝ) = x j - (k j:ℝ) := by
  let s := univ.erase p
  let y := fun i => x i - (k i:ℝ)
  let c := (∑ i ∈ s, y i) / m
  have b : (∑ i ∈ s, (y i - c)^2) ≤ 0 :=
    (rigidity hm x sum p hit k).trans (sub_nonpos.mpr low)
  have e (i : Fin (m+1)) (ne : i ≠ p) : y i = c := by
    have t := single_le_sum (f := fun j => (y j - c)^2)
      (fun _ _ => sq_nonneg _) (show i ∈ s by simp [s,ne])
    nlinarith [t.trans b]
  exact fun i j hi hj => (e i hi).trans (e j hj).symm

end
end DeepThought.WindingBarrier
