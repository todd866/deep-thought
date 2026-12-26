import Mathlib
namespace DeepThought.TowerMemory
open Finset

theorem collision {ι : Type*} [Fintype ι] (w : ι → ℝ) (h : ∑ i, w i = 1) :
    1 ≤ (Fintype.card ι : ℝ) * ∑ i, w i ^ 2 := by
  have z := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1:ℝ)) w
  simpa [h] using z

theorem memory {ι : Type*} [Fintype ι] (w : ι → ℝ) (h : ∑ i, w i = 1)
    (p : ℝ) (same : ∑ i, w i ^ 2 ≤ p) :
    1 ≤ (Fintype.card ι : ℝ) * p :=
  (collision w h).trans (mul_le_mul_of_nonneg_left same (by positivity))

theorem overlap {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (g : ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, y i ≤ g) (tot : ∑ i, x i = 1) :
    ∑ i, x i * y i ≤ g := by
  calc
    _ ≤ ∑ i, x i * g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy i) (hx i)
    _ = _ := by rw [← sum_mul, tot, one_mul]

theorem cells (a b c d : ℝ) (ad : a < d) (cb : c < b) :
    (a ≤ c ∧ c < b) ∨ (c ≤ a ∧ a < d) := by
  rcases le_total a c with h|h
  · exact Or.inl ⟨h,cb⟩
  · exact Or.inr ⟨h,ad⟩

theorem gap (x y : ℝ) (h : 0 < x) (hxy : x ≤ y) :
    Real.log (y/x) ≤ 2*(y-x)/x * Real.log 2 := by
  have l := Real.log_le_sub_one_of_pos (show 0 < y/x from div_pos (h.trans_le hxy) h)
  have u := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at u
  have hb : (1:ℝ) ≤ 2 * Real.log 2 := by linarith
  have e : 2*(y-x)/x * Real.log 2 = (y/x-1)*(2*Real.log 2) := by field_simp
  rw [e]
  exact l.trans (le_mul_of_one_le_right (by rw [sub_nonneg, le_div_iff₀ h]; simpa) hb)
end DeepThought.TowerMemory
