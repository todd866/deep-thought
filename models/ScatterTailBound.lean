import ScatterScans
import ScatterTailDisk

/-! Keep the reference means up to N, then redistribute the entire
remaining squared load arbitrarily. Both scans stay within the total
load in that tail. -/
namespace DeepThought.ScatterTailBound
open ScatterCube ScatterSplit ScatterScans
open ScatterTolerance (μ barrier)
open ScatterShell ScatterSplice
noncomputable section

def amount (p : Cube) (N : ℕ) := 2 * mass (tail N (μ p))

def Fixed (p : Cube) (N : ℕ) (v : Pair) : Prop :=
  front N v.1 = front N (μ p) ∧ front N v.2 = 0 ∧
  (tail N v.1, tail N v.2) ∈ shell (mass (tail N (μ p)))

variable {p : Cube} {N : ℕ} {v : Pair}

theorem summable (p : Cube) : ScatterShell.Finite (μ p) :=
  means_finite (budget p).1.1

theorem estimate (p : Cube) (N : ℕ) :
    amount p N ≤ 4/3 * (1/4 : ℝ)^N := by
  have h := (finite_tail_iff N _).mpr (summable p)
  have a : HasSum (fun j => 2 * ((tail N (μ p)) j)^2) (amount p N) :=
    (Summable.hasSum h).mul_left _
  have b : HasSum (fun j : ℕ => (1/4 : ℝ)^(N+j)) (4/3 * (1/4 : ℝ)^N) := by
    simp only [pow_add]
    convert (hasSum_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((1/4 : ℝ)^N) using 1
    ring
  exact hasSum_le (fun j => ScatterTolerance.cap p (N+j)) a b

theorem total (h : Fixed p N v) : v ∈ shell (mass (μ p)) := by
  have l := (finite_tail_iff N v.1).mp h.2.2.1
  have r := (finite_tail_iff N v.2).mp h.2.2.2.1
  refine ⟨l, r, ?_⟩
  rw [mass_split N l, mass_split N r, mass_split N (summable p), h.1, h.2.1]
  have ht : mass (tail N v.1) + mass (tail N v.2) = mass (tail N (μ p)) := h.2.2.2.2
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add, add_assoc, ht]

theorem early (h : Fixed p N v) {i : ℕ} (hi : i < N) :
    changeIn p v i = 0 ∧ out v i = 0 := by
  have a : v.1 i = μ p i := congrFun h.1 ⟨i, hi⟩
  have b : v.2 i = 0 := congrFun h.2.1 ⟨i, hi⟩
  simp [changeIn, barrier, out, a, b]

private theorem component {u : Scalar} (h : ScatterShell.Finite (tail N u)) {i : ℕ}
    (hi : N ≤ i) : (u i)^2 ≤ mass (tail N u) := by
  have l : ((tail N u) (i-N))^2 ≤ mass (tail N u) :=
    Summable.le_tsum h _ (fun _ _ => sq_nonneg _)
  rwa [tail, Nat.add_sub_of_le hi] at l

theorem in_bounds (h : Fixed p N v) (i : ℕ) :
    -amount p N ≤ changeIn p v i ∧ changeIn p v i ≤ 2 * mass (tail N v.1) := by
  rcases lt_or_ge i N with hi | hi
  · rw [(early h hi).1]
    exact ⟨neg_nonpos.mpr (mul_nonneg (by norm_num) (mass_nonneg _)),
      mul_nonneg (by norm_num) (mass_nonneg _)⟩
  have a := component ((finite_tail_iff N _).mpr (summable p)) hi
  have b := component (u := v.1) h.2.2.1 hi
  unfold changeIn barrier amount
  constructor <;> linarith [sq_nonneg (v.1 i), sq_nonneg (μ p i)]

theorem out_bounds (h : Fixed p N v) (i : ℕ) :
    0 ≤ out v i ∧ out v i ≤ 2 * mass (tail N v.2) := by
  rcases lt_or_ge i N with hi | hi
  · rw [(early h hi).2]
    exact ⟨le_rfl, mul_nonneg (by norm_num) (mass_nonneg _)⟩
  exact ⟨by unfold out; positivity,
    mul_le_mul_of_nonneg_left (component (u := v.2) h.2.2.2.1 hi) (by norm_num)⟩

theorem mixed (h : Fixed p N v) (i j : ℕ) :
    |changeIn p v i + out v j| ≤ amount p N := by
  have ht : mass (tail N v.1) + mass (tail N v.2) = mass (tail N (μ p)) := h.2.2.2.2
  obtain ⟨a, b⟩ := in_bounds h i
  obtain ⟨c, d⟩ := out_bounds h j
  apply abs_le.mpr
  unfold amount at *
  constructor <;> linarith

theorem within {α β : ℝ} (h : Fixed p N v) (hn : 2 ≤ N)
    (ha : amount p N ≤ α) (hb : amount p N ≤ β) :
    put (seed p) v ∈ both p α β := by
  refine admit (total h) (fun i => (mixed h i i).trans ha) ?_
    (fun i => (mixed h (i+2) i).trans hb)
  rw [(early h (i := 0) (by omega)).1, (early h (i := 1) (by omega)).1, add_zero, abs_zero]
  exact (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mass_nonneg _)).trans hb

end
end DeepThought.ScatterTailBound
