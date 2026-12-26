import Mathlib

namespace DeepThought.CutArchive
open Finset Real
noncomputable section

-- rho is the one-edge return probability, normally 1/b. Entry i has
-- one-based depth i+1, and is announced after k(i) more edges.
def risk (ρ : ℝ) (k : ℕ → ℕ) (i : ℕ) := ρ ^ (k i + 1)

def link (ρ x y : ℝ) := (1-x)/(1-ρ*y)
def factor (ρ x : ℝ) := (1-x)/(1-ρ*x)

-- Probability of retaining all releases through i=n. The last block
-- must escape forever, while previous blocks only have to reach the next one.
def archive (ρ : ℝ) (r : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∏ i ∈ range n, link ρ (r i) (r (i+1))) * (1-r n)

variable {ρ : ℝ} {r : ℕ → ℝ}
def Small (r : ℕ → ℝ) := ∀ i, 0 ≤ r i ∧ r i ≤ 1/2

theorem small_risk (a : 0 < ρ) (b : ρ ≤ 1/2) (k : ℕ → ℕ) : Small (risk ρ k) := by
  intro i
  unfold risk
  constructor
  · positivity
  · rw [pow_succ]
    exact le_trans (mul_le_of_le_one_left a.le (pow_le_one₀ a.le (by linarith))) b

theorem next (ρ : ℝ) (r : ℕ → ℝ) (n : ℕ) :
    archive ρ r (n+1) = archive ρ r n * factor ρ (r (n+1)) := by
  unfold archive
  rw [prod_range_succ]
  unfold factor link
  ring

theorem product_rule (ρ : ℝ) (r : ℕ → ℝ) (n : ℕ) :
    archive ρ r n = (1-r 0) * ∏ i ∈ range n, factor ρ (r (i+1)) := by
  induction n with
  | zero => simp [archive]
  | succ n ih => rw [next,ih,prod_range_succ,mul_assoc]

theorem constant_margin (ρ x : ℝ) (n : ℕ) :
    archive ρ (fun _ => x) n = (1-x) * (factor ρ x)^n := by
  rw [product_rule]
  simp

theorem bounds {x : ℝ} (a : 0 ≤ ρ) (b : ρ ≤ 1/2) (h : 0 ≤ x ∧ x ≤ 1/2) :
    1-x ≤ factor ρ x ∧ factor ρ x ≤ 1-x/2 := by
  have p : 0 < 1-ρ*x := by nlinarith [h.1,h.2]
  unfold factor
  rw [le_div_iff₀ p,div_le_iff₀ p]
  have t := mul_nonneg a h.1
  have u := mul_le_mul_of_nonneg_right b h.1
  constructor <;> nlinarith [mul_nonneg t h.1,h.2,h.1]

theorem log_contain {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1/2)
    (hy : 1-x ≤ y ∧ y ≤ 1-x/2) :
    0 < y ∧ -2*x ≤ log y ∧ log y ≤ -x/2 := by
  have p : 0 < y := by linarith [hx.2,hy.1]
  have e := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at e
  have q : y⁻¹ ≤ 1+2*x := by
    rw [inv_le_iff_one_le_mul₀ p]
    nlinarith [hx.1,hx.2,hy.1]
  exact ⟨p,by linarith,by linarith [log_le_sub_one_of_pos p,hy.2]⟩

theorem log_bounds (a : 0 ≤ ρ) (b : ρ ≤ 1/2) (h : Small r) (n : ℕ) :
    0 < archive ρ r n ∧
    -2 * (∑ i ∈ range (n+1), r i) ≤ log (archive ρ r n) ∧
    log (archive ρ r n) ≤ -(∑ i ∈ range (n+1), r i) / 2 := by
  induction n with
  | zero =>
    simp only [archive,range_zero,prod_empty,one_mul,zero_add,sum_range_one]
    exact log_contain (h 0) ⟨le_rfl,by linarith [(h 0).1]⟩
  | succ n ih =>
    obtain ⟨p,l,u⟩ := log_contain (h (n+1)) (bounds a b (h (n+1)))
    rw [next,sum_range_succ,log_mul ih.1.ne' p.ne']
    exact ⟨mul_pos ih.1 p,by linarith [ih.2.1],by linarith [ih.2.2]⟩

-- A strictly positive chance of an archive with no retractions is
-- equivalent to summability of the individual (overlapping) risks.
theorem positive_iff (a : 0 ≤ ρ) (b : ρ ≤ 1/2) (h : Small r) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ archive ρ r n) ↔ Summable r := by
  constructor
  · rintro ⟨δ,p,bound⟩
    apply summable_of_sum_le (c := -2 * log δ) (fun n => (h n).1)
    intro S
    let n := S.sup id
    have sub : S ⊆ range (n+1) := by
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (h i).1)) ?_
    linarith [(log_bounds a b h n).2.2,log_le_log p (bound n)]
  · intro s
    refine ⟨exp (-2 * ∑' i, r i), exp_pos _, fun n => ?_⟩
    have low := log_bounds a b h n
    rw [← log_le_log_iff (exp_pos _) low.1,log_exp]
    have upper := s.sum_le_tsum (range (n+1)) (fun i _ => (h i).1)
    linarith [low.2.1]

theorem margin_test (a : 0 < ρ) (b : ρ ≤ 1/2) (k : ℕ → ℕ) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ n, δ ≤ archive ρ (risk ρ k) n) ↔
      Summable (fun i => ρ ^ k i) := by
  rw [positive_iff a.le b (small_risk a b k)]
  change Summable (fun i => ρ ^ (k i + 1)) ↔ _
  simp only [pow_succ]
  exact summable_mul_right_iff a.ne'

end
end DeepThought.CutArchive
