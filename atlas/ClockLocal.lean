import Mathlib
import ClockMinimax
namespace DeepThought.ClockLocal
open DeepThought.ClockCompletion DeepThought.ClockRadius DeepThought.ClockWindow
  DeepThought.ClockMinimax Filter Topology
noncomputable section

-- Place the first full alignment strictly after t, using a common period M.
def start (M : ℕ) (t : ℝ) (k : ℕ) := M * (⌊t * 2^k / M⌋₊ + 1) - 1

private theorem first (M : ℕ) (hm : 0 < M) (t : ℝ) (k : ℕ) :
    start M t k + 1 = M * (⌊t * 2^k / M⌋₊ + 1) :=
  Nat.sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos _))

theorem bracket (M : ℕ) (hm : 0 < M) (t : ℝ) (ht : 0 ≤ t) (k n : ℕ) :
    t < grid k (start M t k + n + 1) ∧
    grid k (start M t k + n + 1) ≤ t + ((M:ℝ)+n) * (1/2^k) := by
  have a := (div_lt_iff₀ (by positivity : (0:ℝ)<M)).mp
    (Nat.lt_floor_add_one (t*2^k/M))
  have b := (le_div_iff₀ (by positivity : (0:ℝ)<M)).mp
    (Nat.floor_le (by positivity : (0:ℝ) ≤ t*2^k/M))
  unfold grid
  rw [Nat.add_right_comm,first M hm]
  push_cast
  constructor
  · rw [lt_div_iff₀ (by positivity : (0:ℝ)<2^k)]
    linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  · field_simp
    linarith

theorem approach (M : ℕ) (hm : 0 < M) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun k => grid k (start M t k + n + 1)) atTop (𝓝 t) := by
  have h : Tendsto (fun k : ℕ => (1:ℝ)/2^k) atTop (𝓝 0) := by
    simp_rw [one_div,← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have b := (h.const_mul ((M:ℝ)+n)).const_add t
  rw [mul_zero,add_zero] at b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
    (fun k => (bracket M hm t ht k n).1.le) (fun k => (bracket M hm t ht k n).2)

private theorem pattern (M p s n : ℕ) (h : p ∣ M) (hs : M ∣ s+1) :
    p ∣ s+n+1 ↔ p ∣ n := by
  rw [Nat.add_right_comm, Nat.dvd_add_right (dvd_trans h hs)]

def excess (d r : ℕ) (c : ℕ → ℝ) := ∑ i ∈ Finset.range d, (c i - best r i)^2

theorem alignedCost (d r s : ℕ) (c : ℕ → ℝ) (hs : ∀ i < d, dial (i+1) ∣ s+1) :
    score d s r (fun _ => c) 0 = optimum d r + ((r:ℝ)+1)*excess d r c := by
  unfold optimum excess
  rw [constantScore,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have eq : hitsIn s r i = countMax r i := by
    unfold hitsIn countMax
    rw [hits _ _ _ (by unfold dial; omega) (hs i (Finset.mem_range.mp hi))]
    push_cast
    ring
  rw [eq]
  unfold risk best
  field_simp
  ring

-- A single right limit is enough. The value at t itself plays no role.
theorem localLimit (d r : ℕ) (t : ℝ) (ht : 0 ≤ t) (f : ℝ → ℕ → ℝ)
    (c : ℕ → ℝ) (hf : Tendsto f (𝓝[>] t) (𝓝 c)) :
    Tendsto (fun k : ℕ => score d (start (dial d).factorial t k) r f (1/2^k))
      atTop (𝓝 (optimum d r + ((r:ℝ)+1)*excess d r c)) := by
  let M := (dial d).factorial
  have hm : 0 < M := Nat.factorial_pos _
  have dv (i : ℕ) (hi : i < d) : dial (i+1) ∣ M :=
    Nat.dvd_factorial (by unfold dial; omega) (by unfold dial; omega)
  have base : M ∣ M-1+1 := by rw [Nat.sub_add_cancel hm]
  rw [← alignedCost d r (M-1) c (fun i hi => dvd_trans (dv i hi) base)]
  unfold score
  apply tendsto_finsetSum
  intro n _
  apply tendsto_finsetSum
  intro i hi
  have h := dv i (Finset.mem_range.mp hi)
  have a : Tendsto (fun k => grid k (start M t k + n + 1)) atTop (𝓝[>] t) :=
    tendsto_inf.mpr ⟨approach M hm t ht n, tendsto_principal.mpr
          (Eventually.of_forall fun k => (bracket M hm t ht k n).1)⟩
  have b := (continuous_apply i).continuousAt.tendsto.comp (hf.comp a)
  have e (k : ℕ) : dial (i+1) ∣ start M t k + n + 1 ↔ dial (i+1) ∣ n :=
    pattern M _ _ n h (by rw [first M hm]; exact dvd_mul_right _ _)
  simp only [pattern M _ _ n h base]
  have z := (b.sub_const (if dial (i+1) ∣ n then amp i else 0)).pow 2
  unfold M at e z
  simpa only [Function.comp_def, grid, div_eq_mul_inv, one_mul, e] using z

def withinBudget (d r : ℕ) (f : ℝ → ℕ → ℝ) (a b E : ℝ) :=
  ∀ s k : ℕ, a < grid k (s+1) → grid k (s+(r+1)) < b →
    score d s r f (1/2^k) ≤ E

theorem penalty (d r : ℕ) (a b t E : ℝ) (ht : 0 ≤ t) (ha : a ≤ t) (hb : t < b)
    (f : ℝ → ℕ → ℝ) (c : ℕ → ℝ) (hf : Tendsto f (𝓝[>] t) (𝓝 c))
    (fit : withinBudget d r f a b E) :
    optimum d r + ((r:ℝ)+1)*excess d r c ≤ E := by
  apply le_of_tendsto (localLimit d r t ht f c hf)
  have h := approach (dial d).factorial (Nat.factorial_pos _) t ht r
  filter_upwards [h.eventually (gt_mem_nhds hb)] with k hk
  apply fit
  · simpa using ha.trans_lt (bracket (dial d).factorial (Nat.factorial_pos _) t ht k 0).1
  · rwa [← Nat.add_assoc]

theorem rigidity (d r : ℕ) (a b t : ℝ) (ht : 0 ≤ t) (ha : a ≤ t) (hb : t < b)
    (f : ℝ → ℕ → ℝ) (c : ℕ → ℝ) (hf : Tendsto f (𝓝[>] t) (𝓝 c))
    (fit : withinBudget d r f a b (optimum d r)) :
    ∀ i < d, c i = best r i := by
  have h := penalty d r a b t _ ht ha hb f c hf fit
  intro i hi
  by_contra ne
  have pos : 0 < excess d r c := by
    unfold excess
    exact Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i,Finset.mem_range.mpr hi,sq_pos_of_ne_zero (sub_ne_zero.mpr ne)⟩
  exact (not_lt_of_ge h) (lt_add_of_pos_right _ (by positivity))

theorem intervalMinimax (d r : ℕ) (hr : 0 < r) (a b E : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    (∃ f, withinBudget d r f a b E ∧
      ∃ t ∈ Set.Ioo a b, ∃ c, Tendsto f (𝓝[>] t) (𝓝 c)) ↔ optimum d r ≤ E := by
  constructor
  · rintro ⟨f,fit,t,⟨lo,hi⟩,c,hf⟩
    have h := penalty d r a b t E (ha.trans lo.le) lo.le hi f c hf fit
    exact le_trans (le_add_of_nonneg_right (by unfold excess; positivity)) h
  · intro h
    obtain ⟨t,lo,hi⟩ := exists_between hab
    exact ⟨fun _ => best r,fun s _ _ _ => (achieve d s r hr _).trans h,
      t,⟨lo,hi⟩,best r,tendsto_const_nhds⟩
end
end DeepThought.ClockLocal
