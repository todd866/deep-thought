import SilentMask
namespace DeepThought.SilentBands
open DeepThought.SilentMask Filter
noncomputable section
open scoped Classical

def radius (j : ℕ) := (j+1).factorial
def win (n : ℕ) := Finset.Ico (-(n:ℤ)) (n:ℤ)
def omitAt (k : ℤ) := ∃ j : ℕ, j % 2 = 0 ∧ k ∈ win (radius (j+1)) ∧ k ∉ win (radius j)
def count (n : ℕ) := (free omitAt n).card
def rate (n : ℕ) : ℝ := count n / (4*n:ℝ)

theorem grow (j : ℕ) : radius (j+1) = (j+2)*radius j := Nat.factorial_succ _
theorem rising : StrictMono radius := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [grow]
  have a : 0 < radius j := Nat.factorial_pos _
  nlinarith

theorem nested {m n : ℕ} (h : m ≤ n) : win m ⊆ win n := by
  intro k hk
  simp only [win,Finset.mem_Ico] at hk ⊢
  omega

theorem size (n : ℕ) : (win n).card = 2*n := by
  rw [win,Int.card_Ico]
  omega

theorem cap (n : ℕ) : count n ≤ 2*n := by
  rw [← size]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem dense (j : ℕ) (p : j%2 = 0) :
    2*radius (j+1) ≤ count (radius (j+1)) + 2*radius j := by
  have sub : win (radius (j+1)) ⊆ free omitAt (radius (j+1)) ∪ win (radius j) := by
    intro k hk
    by_cases a : k ∈ win (radius j)
    · exact Finset.mem_union_right _ a
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk,j,p,hk,a⟩)
  have u := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [size,size] at u
  exact u

theorem sparse (j : ℕ) (p : j%2 = 1) : count (radius (j+1)) ≤ 2*radius j := by
  rw [← size]
  apply Finset.card_le_card
  intro k hk
  obtain ⟨a,l,e,b,c⟩ := Finset.mem_filter.mp hk
  rcases lt_or_ge l j with lt|ge
  · exact nested (rising.monotone (show l+1 ≤ j by omega)) b
  · exact False.elim (c (nested (rising.monotone (show j+1 ≤ l by omega)) a))

theorem bounds (n : ℕ) : 0 ≤ rate n ∧ rate n ≤ 1/2 := by
  by_cases h : n = 0
  · simp [h,rate]
  have a : (count n:ℝ) ≤ 2*n := by exact_mod_cast cap n
  unfold rate
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem oscillates (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ m n : ℕ, N ≤ m ∧ m < n ∧ rate m < ε ∧ 1/2-ε < rate n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  rw [div_lt_iff₀ he] at hk
  let j := 2*(k+N)+1
  have huge (l : ℕ) (hl : j ≤ l) :
      (2:ℝ)*radius l < ε*(4*radius (l+1)) := by
    have a : (k:ℝ) ≤ l := by exact_mod_cast (show k ≤ l by unfold j at hl; omega)
    have b : 1 < (l+2:ℝ)*ε := by nlinarith
    have c : (0:ℝ) < radius l := by exact_mod_cast Nat.factorial_pos (l+1)
    rw [grow]
    push_cast
    nlinarith [mul_lt_mul_of_pos_right b c]
  have u := sparse j (by unfold j; omega)
  have v := dense (j+1) (by unfold j; omega)
  have x : (count (radius (j+1)):ℝ) ≤ 2*radius j := by exact_mod_cast u
  have y : (2:ℝ)*radius (j+1+1) ≤ count (radius (j+1+1))+2*radius (j+1) := by exact_mod_cast v
  have pos (k : ℕ) : 0 < radius k := Nat.factorial_pos _
  refine ⟨radius (j+1),radius (j+1+1),?_,rising (by omega),?_,?_⟩
  · exact le_trans (show N ≤ j+1 by unfold j; omega) (rising.id_le (j+1))
  · rw [rate,div_lt_iff₀ (by have := pos (j+1); positivity)]
    exact x.trans_lt (huge j le_rfl)
  · rw [rate,lt_div_iff₀ (by have := pos (j+1+1); positivity)]
    linarith [huge (j+1) (by omega)]

theorem increment (n : ℕ) : count (n+1) ≤ count n + 2 := by
  have u : free omitAt (n+1) ⊆ insert (-(n:ℤ)-1) (insert (n:ℤ) (free omitAt n)) := by
    intro k hk
    simp only [free,Finset.mem_filter,Finset.mem_Ico,Finset.mem_insert] at hk ⊢
    by_cases a : k = -(n:ℤ)-1
    · exact Or.inl a
    by_cases b : k = n
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr ⟨⟨by omega,by omega⟩,hk.2⟩)
  have a := (Finset.card_le_card u).trans (Finset.card_insert_le _ _)
  have b := Finset.card_insert_le (n:ℤ) (free omitAt n)
  unfold count
  omega

theorem intermediate (t ε : ℝ) (lo : 0 < t) (hi : t < 1/2) (he : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ t ≤ rate n ∧ rate n < t+ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  rw [div_lt_iff₀ he] at hk
  obtain ⟨m,l,hm,_,a,b⟩ := oscillates (min t (1/2-t)) (lt_min lo (by linarith)) (N+k+1)
  have low := a.trans_le (min_le_left _ _)
  have high : t < rate l := by linarith [min_le_right t (1/2-t)]
  have ex : ∃ i, m ≤ i ∧ t ≤ rate i := ⟨l,by omega,high.le⟩
  let i := Nat.find ex
  have z : m ≤ i ∧ t ≤ rate i := Nat.find_spec ex
  have strict : m < i := lt_of_le_of_ne z.1 (fun e => low.not_ge (e.symm ▸ z.2))
  have prev : rate (i-1) < t := lt_of_not_ge (fun e =>
    Nat.find_min ex (show i-1 < i by omega) ⟨by omega,e⟩)
  have p : 0 < i-1 := by omega
  have u : (count i:ℝ) ≤ count (i-1)+2 := by
    exact_mod_cast (show count i ≤ count (i-1)+2 by simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using increment (i-1))
  have w : (k:ℝ) ≤ i := by exact_mod_cast (show k ≤ i by omega)
  rw [rate,div_lt_iff₀ (by positivity)] at prev
  rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one] at prev
  refine ⟨i,by omega,z.2,?_⟩
  rw [rate,div_lt_iff₀ (by have : 0 < i := (by omega); positivity)]
  nlinarith

theorem noLimit (t : ℝ) : ¬ Tendsto rate atTop (nhds t) := by
  intro h
  obtain ⟨N,a⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h (1/10) (by norm_num))
  obtain ⟨m,n,b,c,d,e⟩ := oscillates (1/10) (by norm_num) N
  have x := a m b
  have y := a n (by omega)
  rw [Real.dist_eq,abs_lt] at x y
  linarith
end
end DeepThought.SilentBands
