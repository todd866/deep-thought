import PhasePlateau
/-! Slice width for a finite run of small lifted closures. -/
namespace DeepThought.PhaseSurvival
open PhaseDrift Finset
noncomputable section
variable {k n : ℕ} {x y : ℕ → ℝ} {B : ℝ}

def Run (k n : ℕ) (B : ℝ) (x : ℕ → ℝ) :=
  (∀ i, i < k+n → |x i| ≤ B) ∧ (∀ i, i < n → ∃ z : ℤ, residual k x i = z)

theorem same (h : Run k n B x) (small : 4*B < 1) (i : ℕ) (hi : i < n) :
    residual k x i = residual k x 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨z,hz⟩ := h.2 i (by omega)
    obtain ⟨w,hw⟩ := h.2 (i+1) hi
    have e := congrFun (slide k x) i
    simp only [diff,triple,hz,hw] at e
    have a := abs_le.mp (h.1 i (by omega))
    have b := abs_le.mp (h.1 (i+k) (by omega))
    have c := abs_le.mp (h.1 (i+k+1) (by omega))
    have lo : (z : ℝ) - 1 < w := by linarith
    have up : (w : ℝ) < z + 1 := by linarith
    have l : z - 1 < w := by exact_mod_cast lo
    have u : w < z + 1 := by exact_mod_cast up
    rw [hw,show w = z by omega,← hz,ih (by omega)]

theorem initial (hx : Run (k+1) n B x) (hy : Run (k+1) n B y)
    (small : 4*B < 1) (common : ∀ j, j < k → x j = y j) (pos : 0 < n) :
    residual (k+1) x 0 = residual (k+1) y 0 := by
  obtain ⟨z,hz⟩ := hx.2 0 pos
  obtain ⟨w,hw⟩ := hy.2 0 pos
  rw [hz,hw]
  simp only [PhaseDrift.residual,zero_add,sum_range_succ] at hz hw
  have eq : ∑ j ∈ range k, x j = ∑ j ∈ range k, y j :=
    sum_congr rfl fun j hj => common j (mem_range.mp hj)
  have a := abs_le.mp (hx.1 k (by omega))
  have b := abs_le.mp (hx.1 (k+1) (by omega))
  have c := abs_le.mp (hy.1 k (by omega))
  have d := abs_le.mp (hy.1 (k+1) (by omega))
  have lo : (z : ℝ) - 1 < w := by linarith
  have up : (w : ℝ) < z + 1 := by linarith
  have l : z - 1 < w := by exact_mod_cast lo
  have u : w < z + 1 := by exact_mod_cast up
  rw [show w = z by omega]

theorem width (hx : Run (k+1) n B x) (hy : Run (k+1) n B y)
    (small : 4*B < 1) (common : ∀ j, j < k → x j = y j)
    (g : ℕ → ℝ) (early : ∀ j, j < k → g j = 0) (last : g k = 1)
    (law : ∀ i, residual (k+1) g i = 0) :
    |g (k+n) * (x k - y k)| ≤ 2*B := by
  have eq (t : ℕ) (ht : t < k+1+n) : x t-y t = g t*(x k-y k) := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rcases lt_trichotomy t k with low | mid | high
      · rw [common t low,early t low,zero_mul,sub_self]
      · rw [mid,last,one_mul]
      obtain ⟨i,rfl⟩ : ∃ i, t = i+(k+1) := ⟨t-(k+1),by omega⟩
      have hi : i < n := by omega
      have e := (same hx small i hi).trans
        ((initial hx hy small common (by omega)).trans (same hy small i hi).symm)
      have f := law i
      unfold PhaseDrift.residual at e f
      have q : (∑ j ∈ range (k+1), (x (i+j)-y (i+j))) =
          ∑ j ∈ range (k+1), g (i+j)*(x k-y k) := by
        apply sum_congr rfl
        intro j hj
        have h := mem_range.mp hj
        exact ih (i+j) (by omega) (by omega)
      rw [sum_sub_distrib,← sum_mul,← sub_eq_zero.mp f] at q
      linarith
  rw [← eq (k+n) (by omega),abs_le]
  have a := abs_le.mp (hx.1 (k+n) (by omega))
  have b := abs_le.mp (hy.1 (k+n) (by omega))
  constructor <;> linarith

end
end DeepThought.PhaseSurvival
