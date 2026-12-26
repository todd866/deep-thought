import Mathlib
namespace DeepThought.VariationClock
open Finset
noncomputable section

variable {I : Type*} (s : Finset I) (x w : I → ℝ)
def length := ∑ i ∈ s, |x i|
def cost := ∑ i ∈ s, x i ^ 2 / w i
def share (i : I) := |x i| / length s x

theorem excess (pos : ∀ i ∈ s, 0 < w i) (budget : ∑ i ∈ s, w i = 1) :
    cost s x w - length s x ^ 2 =
      ∑ i ∈ s, (|x i| - length s x * w i)^2 / w i := by
  have h : ∀ i ∈ s, (|x i| - length s x * w i)^2 / w i =
      x i ^ 2 / w i - 2 * length s x * |x i| + length s x ^ 2 * w i := by
    intro i hi
    have hw := (pos i hi).ne'
    rw [sub_sq, sq_abs]
    field_simp
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, budget]
  unfold cost length
  ring

theorem minimum (pos : ∀ i ∈ s, 0 < w i) (budget : ∑ i ∈ s, w i = 1)
    (live : 0 < length s x) :
    length s x ^ 2 ≤ cost s x w ∧
    (cost s x w = length s x ^ 2 ↔ ∀ i ∈ s, w i = share s x i) := by
  have nn : ∀ i ∈ s, 0 ≤ (|x i| - length s x * w i)^2 / w i :=
    fun i hi => div_nonneg (sq_nonneg _) (pos i hi).le
  constructor
  · rw [← sub_nonneg, excess s x w pos budget]
    exact sum_nonneg nn
  rw [← sub_eq_zero, excess s x w pos budget, sum_eq_zero_iff_of_nonneg nn]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  simp only [div_eq_zero_iff, (pos i hi).ne', or_false, sq_eq_zero_iff, sub_eq_zero,
    share, eq_div_iff live.ne']
  rw [mul_comm, eq_comm]

theorem attainable (live : 0 < length s x) (moves : ∀ i ∈ s, x i ≠ 0) :
    (∀ i ∈ s, 0 < share s x i) ∧ (∑ i ∈ s, share s x i) = 1 ∧
      cost s x (share s x) = length s x ^ 2 := by
  have h : ∀ i ∈ s, 0 < share s x i := fun i hi =>
    div_pos (abs_pos.mpr (moves i hi)) live
  have b : (∑ i ∈ s, share s x i) = 1 := by
    unfold share
    rw [← sum_div]
    exact div_self live.ne'
  exact ⟨h, b, (minimum s x _ h b live).2.mpr (fun _ _ => rfl)⟩

theorem block (t : Finset I) (sub : t ⊆ s)
    (pos : ∀ i ∈ s, 0 < w i) (budget : ∑ i ∈ s, w i = 1)
    (live : 0 < length s x) (best : cost s x w = length s x ^ 2) :
    ∑ i ∈ t, w i = length t x / length s x := by
  rw [sum_congr rfl (fun i hi => (minimum s x w pos budget live).2.mp best i (sub hi))]
  exact (sum_div _ _ _).symm

theorem refine_cost (a b z : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a*z)^2/a + (b*z)^2/b = ((a+b)*z)^2/(a+b) := by
  have h := add_pos ha hb
  field_simp

theorem detour (a b : ℝ) (h : a*b < 0) : |a+b| < |a|+|b| := by
  rcases mul_neg_iff.mp h with ⟨p,n⟩|⟨n,p⟩
  · rw [abs_of_pos p, abs_of_neg n]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_neg n, abs_of_pos p]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem weighted_abs (f : I → ℝ) (pos : ∀ i ∈ s, 0 < w i)
    (budget : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, |f i|)^2 ≤ ∑ i ∈ s, f i ^ 2 / w i := by
  have h := excess s f w pos budget
  have u : 0 ≤ ∑ i ∈ s, (|f i| - length s f * w i)^2 / w i :=
    sum_nonneg (fun i hi => div_nonneg (sq_nonneg _) (pos i hi).le)
  rw [← h] at u
  exact sub_nonneg.mp u

theorem deviation (t : Finset I) (sub : t ⊆ s)
    (pos : ∀ i ∈ s, 0 < w i) (budget : ∑ i ∈ s, w i = 1) :
    4 * (length t x - length s x * ∑ i ∈ t, w i)^2 ≤
      cost s x w - length s x ^ 2 := by
  classical
  let f := fun i => |x i| - length s x * w i
  have h : ∑ i ∈ s, f i = 0 := by
    unfold f
    rw [sum_sub_distrib, ← mul_sum, budget, mul_one]
    exact sub_self _
  have z : (∑ i ∈ s \ t, f i) = -(∑ i ∈ t, f i) := by
    exact eq_neg_of_add_eq_zero_left ((sum_sdiff sub).trans h)
  have a := abs_sum_le_sum_abs f t
  have b := abs_sum_le_sum_abs f (s \ t)
  rw [z, abs_neg] at b
  have d : 2*|∑ i ∈ t, f i| ≤ ∑ i ∈ s, |f i| := by
    rw [← sum_sdiff sub (f := fun i => |f i|)]
    linarith
  have g := pow_le_pow_left₀ (by positivity) d 2
  rw [mul_pow, sq_abs] at g
  have e : ∑ i ∈ t, f i = length t x - length s x * ∑ i ∈ t, w i := by
    simp only [f, sum_sub_distrib, ← mul_sum, length]
  rw [e] at g
  rw [excess s x w pos budget]
  exact le_trans (by norm_num at g; exact g) (weighted_abs s w f pos budget)

theorem relative_error (t : Finset I) (sub : t ⊆ s)
    (pos : ∀ i ∈ s, 0 < w i) (budget : ∑ i ∈ s, w i = 1)
    (live : 0 < length s x) (e : ℝ)
    (near : cost s x w ≤ (1+e)*length s x^2) :
    4 * (length t x / length s x - ∑ i ∈ t, w i)^2 ≤ e := by
  have h := deviation s x w t sub pos budget
  field_simp
  nlinarith [h, near]

/-- A closed walk with a nonzero prefix error attains the constant. -/
theorem sharp :
    ∃ (x w : Fin 3 → ℝ), (∑ i, x i) = 0 ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
      let d := |x 0| - length univ x * w 0
      d ≠ 0 ∧ 4*d^2 = cost univ x w - length univ x ^ 2 := by
  refine ⟨![2,-3,1], ![1/2,3/8,1/8], ?_⟩
  norm_num [length, cost, Fin.sum_univ_succ, Fin.forall_fin_succ]

end
end DeepThought.VariationClock
