import Mathlib
import ClockRadius
namespace DeepThought.ClockMean
open DeepThought.ClockCompletion DeepThought.DyadicClock DeepThought.ClockRadius
noncomputable section

def weight (i : ℕ) : ℝ := Real.sqrt (1 / ((i:ℝ)+1))
def pulse (z : Bank ℕ ℕ) (i : ℕ) := signed weight z i + weight i
def error (d : ℕ) (b : ℕ → ℝ) (z : Bank ℕ ℕ) :=
  ∑ i ∈ Finset.range d, (b i - pulse z i)^2

-- The whole infinite pulse vector has finite support at every
-- positive grid time, although the supports grow without bound.
theorem active (k n i : ℕ) :
    move dial k n bank 0 (i+1) = 0 ↔ dial (i+1) ∣ n := by
  let p := dial (i+1)
  change (0+offset p k n)%p = 0 ↔ p ∣ n
  rw [Nat.zero_add,Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro z
    have e : offset p k n * 2^k % p = n%p := by
      unfold offset; rw [Nat.mul_right_comm]; exact reduce _ k n (by unfold p dial; omega)
    rw [← e,Nat.mul_mod,z,zero_mul,Nat.zero_mod]
  · intro z; unfold offset; rw [Nat.mul_mod,z,zero_mul,Nat.zero_mod]

theorem support (k n : ℕ) (pos : 0 < n) (i : ℕ) (hi : n ≤ i) :
    pulse (move dial k n bank) i = 0 := by
  have miss : ¬ dial (i+1) ∣ n := by
    intro h; have := Nat.le_of_dvd pos h; unfold dial at this; omega
  simp [pulse,signed,active,miss]

private theorem count (k i N : ℕ) :
    ∑ n ∈ Finset.range N, ((0:ℝ)-pulse (move dial k (n+1) bank) i)^2 =
      (↑(N / dial (i+1)):ℝ) * (4 / ((i:ℝ)+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ,ih,Nat.succ_div]
    by_cases h : dial (i+1) ∣ N+1
    · have sq : weight i ^ 2 = 1 / ((i:ℝ)+1) := Real.sq_sqrt (by positivity)
      simp only [pulse,signed,active,h,ite_true,Nat.cast_add,Nat.cast_one]
      ring_nf at sq ⊢
      linarith
    · simp [pulse,signed,active,h]

theorem total (k d N : ℕ) :
    ∑ n ∈ Finset.range N, error d (fun _ => 0) (move dial k (n+1) bank) =
      ∑ i ∈ Finset.range d, (↑(N / dial (i+1)):ℝ) * (4 / ((i:ℝ)+1)) := by
  unfold error
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => count k i N)

private theorem oneTerm (i N : ℕ) :
    (↑(N / dial (i+1)):ℝ) * (4 / ((i:ℝ)+1)) ≤
      (N:ℝ) * (8/3) * (1/((i:ℝ)+1) - 1/((i:ℝ)+2)) := by
  calc
    _ ≤ ((N:ℝ) / (dial (i+1):ℝ)) * (4 / ((i:ℝ)+1)) :=
      mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
    _ ≤ _ := by
      unfold dial
      push_cast
      field_simp
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (α:=ℝ) N)]

theorem average (k d N : ℕ) (pos : 0 < N) :
    (∑ n ∈ Finset.range N, error d (fun _ => 0) (move dial k (n+1) bank)) / N ≤ 8/3 := by
  rw [total,div_le_iff₀ (by positivity : (0:ℝ)<N)]
  apply le_trans (Finset.sum_le_sum (s:=Finset.range d) (fun i _ => oneTerm i N))
  rw [← Finset.mul_sum]
  have tel : ∑ i ∈ Finset.range d, (1/((i:ℝ)+1) - 1/((i:ℝ)+2)) = 1-1/((d:ℝ)+1) := by
    induction d with
    | zero => norm_num
    | succ d ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring
  rw [tel,mul_comm (8/3:ℝ)]
  exact mul_le_of_le_one_right (by positivity) (by simp; positivity)

theorem worst (E : ℝ) :
    ¬ ∃ f : ℝ → ℕ → ℝ, Continuous f ∧ ∀ d, tracks dial bank (error d) E f := by
  rintro ⟨f,hf,h⟩
  let g := fun t i => f t i - weight i
  have bound : ∀ d, ∑ i ∈ Finset.range d, weight i ^ 2 ≤ E := by
    apply (infiniteCost weight E).mp
    refine ⟨g,by unfold g; fun_prop,?_⟩
    intro d k n lo hi
    have eq : lossAt weight d (g (grid k n)) (move dial k n bank) =
        error d (f (grid k n)) (move dial k n bank) := by
      unfold lossAt error
      apply Finset.sum_congr rfl
      intro i _
      unfold g pulse; ring
    rw [eq]; exact h d k n lo hi
  obtain ⟨d,lt⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (Filter.eventually_gt_atTop E)).exists
  have sq (i : ℕ) : weight i^2=1/((i:ℝ)+1) := Real.sq_sqrt (by positivity)
  exact lt.not_ge (by simpa only [sq] using bound d)

-- The pulse depends on divisibility of the index alone, so every
-- smaller dyadic interval starting at zero contains the same problem.
theorem burst (f : ℝ → ℕ → ℝ) (hf : Continuous f) (E δ : ℝ) (pos : 0 < δ) :
    ∃ k n d, 0 < grid k n ∧ grid k n < δ ∧
      E < error d (f (grid k n)) (move dial k n bank) := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one pos (show (1:ℝ)/2 < 1 by norm_num)
  rw [div_pow,one_pow] at hj
  by_contra! bounded
  apply worst E
  refine ⟨fun t => f (t/2^j),by fun_prop,?_⟩
  intro d k n lo hi
  have time : grid (k+j) n = grid k n / 2^j := by
    unfold grid; rw [pow_add]
    field_simp
  have a : 0 < grid (k+j) n := by rw [time]; positivity
  have b : grid (k+j) n < δ := by
    rw [time]; exact lt_of_le_of_lt (div_le_div_of_nonneg_right hi (by positivity)) hj
  have e : error d (f (grid k n/2^j)) (move dial k n bank) =
      error d (f (grid (k+j) n)) (move dial (k+j) n bank) := by
    rw [time]
    unfold error
    apply Finset.sum_congr rfl
    intro i _
    simp only [pulse,signed,active]
  rw [e]
  exact bounded (k+j) n d a b

end
end DeepThought.ClockMean
