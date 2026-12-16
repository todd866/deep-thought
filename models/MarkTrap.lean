import Mathlib.Analysis.Real.Sqrt

/-! A one-dimensional negative control for reversible recording.

The map `mark` is a bijection with inverse `unmark`. Its square-root
branch makes a disturbance of size `1/4` unable to cross the origin when
the state is already at distance at least `1/4`. Larger errors allow a finite path to zero from either endpoint.
-/
namespace DeepThought.MarkTrap
noncomputable section

def mark (x : ℝ) : ℝ := if 0 ≤ x then √x else -√(-x)

def unmark (x : ℝ) : ℝ := x * |x|

theorem mark_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ mark x := by
  simp [mark, h]

theorem mark_nonpos {x : ℝ} (h : x ≤ 0) : mark x ≤ 0 := by
  by_cases hx : 0 ≤ x
  · have : x = 0 := le_antisymm h hx
    simp [mark, this]
  · simp [mark, hx]

theorem mark_sq {x : ℝ} (h : 0 ≤ x) : (mark x)^2 = x := by
  simp [mark, h, Real.sq_sqrt h]

theorem mark_neg_sq {x : ℝ} (h : x ≤ 0) : (mark x)^2 = -x := by
  by_cases hx : 0 ≤ x
  · have : x = 0 := le_antisymm h hx
    simp [mark, this]
  · simp [mark, hx, Real.sq_sqrt (neg_nonneg.mpr h)]

theorem unmark_mark (x : ℝ) : unmark (mark x) = x := by
  by_cases h : 0 ≤ x
  · rw [show mark x = √x by simp [mark, h]]
    rw [unmark, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt h]
  · have hx : x ≤ 0 := le_of_not_ge h
    rw [show mark x = -√(-x) by simp [mark, h]]
    rw [unmark, abs_of_nonpos (neg_nonpos.mpr (Real.sqrt_nonneg _))]
    nlinarith [Real.sq_sqrt (neg_nonneg.mpr hx)]

theorem mark_unmark (x : ℝ) : mark (unmark x) = x := by
  by_cases h : 0 ≤ x
  · rw [unmark, abs_of_nonneg h]
    have hp : 0 ≤ x * x := mul_nonneg h h
    rw [show mark (x * x) = √(x * x) by simp [mark, hp]]
    nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg (x * x)]
  · have hx : x ≤ 0 := le_of_not_ge h
    rw [unmark, abs_of_nonpos hx]
    have hsq : 0 < x ^ 2 := sq_pos_of_neg (lt_of_not_ge h)
    have hnot : ¬ 0 ≤ -(x ^ 2) := by linarith
    rw [show x * -x = -(x ^ 2) by ring]
    rw [show mark (-(x ^ 2)) = -√(x ^ 2) by simp [mark, hnot]]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hx]
    ring

theorem mark_bijective : Function.Bijective mark := by
  exact ⟨fun x y h => by rw [← unmark_mark x, ← unmark_mark y, h],
    fun y => ⟨unmark y, mark_unmark y⟩⟩

theorem square_gap {x : ℝ} (hx : 0 ≤ x) :
    √x - x ≤ (1 : ℝ) / 4 := by
  have hs := Real.sq_sqrt hx
  have hn := sq_nonneg (√x - (1 : ℝ) / 2)
  nlinarith [Real.sqrt_nonneg x]

theorem mark_positive {x : ℝ} (hx : (1 : ℝ) / 4 ≤ x) :
    (1 : ℝ) / 2 ≤ mark x := by
  have h : 0 ≤ x := by linarith
  rw [show mark x = √x by simp [mark, h]]
  nlinarith [Real.sq_sqrt h, Real.sqrt_nonneg x]

theorem mark_negative {x : ℝ} (hx : x ≤ -(1 : ℝ) / 4) :
    mark x ≤ -(1 : ℝ) / 2 := by
  have h : 0 ≤ -x := by linarith [hx]
  have hn : ¬ 0 ≤ x := by linarith
  rw [show mark x = -√(-x) by simp [mark, hn]]
  have hs : (1 : ℝ) / 2 ≤ √(-x) := by
    nlinarith [Real.sq_sqrt h, Real.sqrt_nonneg (-x)]
  linarith

theorem trap {x y : ℝ} (haway : (1 : ℝ) / 4 ≤ |x|)
    (he : |y - mark x| ≤ (1 : ℝ) / 4) :
    (1 : ℝ) / 4 ≤ |y| ∧ 0 ≤ x * y := by
  by_cases h : 0 ≤ x
  · have hxa : (1 : ℝ) / 4 ≤ x := by simpa [abs_of_nonneg h] using haway
    have hm := mark_positive hxa
    have hypos : (1 : ℝ) / 4 ≤ y := by linarith [abs_le.mp he]
    refine ⟨by simpa [abs_of_nonneg (by linarith : 0 ≤ y)] using hypos, ?_⟩
    positivity
  · have hxneg : x ≤ -(1 : ℝ) / 4 := by
      rw [abs_of_nonpos (le_of_not_ge h)] at haway
      linarith
    have hm := mark_negative hxneg
    have hyneg : y ≤ -(1 : ℝ) / 4 := by linarith [abs_le.mp he]
    refine ⟨by rw [abs_of_nonpos (le_trans hyneg (by norm_num))]; linarith, ?_⟩
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h) (le_trans hyneg (by norm_num))

theorem mark_neg (x : ℝ) : mark (-x) = -mark x := by
  by_cases h : 0 ≤ x
  · by_cases hz : x = 0
    · subst x; simp [mark]
    · have hp : 0 < x := lt_of_le_of_ne h (Ne.symm hz)
      simp [mark, h, not_le.mpr hp]
  · have hx : x ≤ 0 := le_of_not_ge h
    simp [mark, h, neg_nonneg.mpr hx]

theorem mark_eq_diff (x : ℝ) : mark x = √x - √(-x) := by
  by_cases h : 0 ≤ x
  · have hz : √(-x) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
    simp [mark, h, hz]
  · have hx : x ≤ 0 := le_of_not_ge h
    have hz : √x = 0 := Real.sqrt_eq_zero_of_nonpos hx
    simp [mark, h, hz]

theorem continuous_mark : Continuous mark := by
  rw [show mark = (fun x : ℝ => √x - √(-x)) by
    funext x; exact mark_eq_diff x]
  fun_prop

theorem continuous_unmark : Continuous unmark := by
  unfold unmark
  fun_prop

def path (δ : ℝ) (n : ℕ) : ℝ := max 0 (1 - (n : ℝ) * (δ - 1 / 4))

theorem path_nonneg (δ : ℝ) (n : ℕ) : 0 ≤ path δ n := by
  exact le_max_left _ _

theorem path_le_one {δ : ℝ} (hδ : 1 / 4 ≤ δ) (n : ℕ) : path δ n ≤ 1 := by
  unfold path
  apply max_le
  · norm_num
  · have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    exact sub_le_self 1 (mul_nonneg hn (sub_nonneg.mpr hδ))

theorem path_step {δ : ℝ} (hδ : 1 / 4 < δ) (n : ℕ) :
    |path δ (n + 1) - mark (path δ n)| ≤ δ := by
  have h := path_nonneg δ n
  have upper := path_le_one hδ.le n
  have mono : path δ (n+1) ≤ path δ n := by
    unfold path
    exact max_le_max le_rfl (by push_cast; linarith)
  have travel : path δ n ≤ path δ (n+1) + (δ - 1/4) := by
    have hn := path_nonneg δ (n+1)
    have left : 1 - ((n+1 : ℕ) : ℝ) * (δ - 1/4) ≤ path δ (n+1) := le_max_right _ _
    push_cast at left
    apply max_le <;> linarith
  have low : path δ n ≤ √(path δ n) := by
    nlinarith [Real.sq_sqrt h,Real.sqrt_nonneg (path δ n)]
  rw [show mark (path δ n) = √(path δ n) by simp [mark,h]]
  exact abs_le.mpr ⟨by linarith [square_gap h],by linarith⟩

theorem path_zero_exists {δ : ℝ} (hδ : 1 / 4 < δ) :
    ∃ n : ℕ, path δ n = 0 := by
  let q : ℝ := δ - 1 / 4
  have hq : 0 < q := by dsimp [q]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / q)
  have hmul : 1 < (n : ℝ) * q := by
    apply (div_lt_iff₀ hq).mp
    exact hn
  refine ⟨n, ?_⟩
  have hnq : 1 - (n : ℝ) * q ≤ 0 := by linarith
  unfold path
  dsimp [q] at hnq ⊢
  rw [max_eq_left]
  exact hnq

def negativePath (δ : ℝ) (n : ℕ) : ℝ := -path δ n

theorem negativePath_step {δ : ℝ} (hδ : 1 / 4 < δ) (n : ℕ) :
    |negativePath δ (n + 1) - mark (negativePath δ n)| ≤ δ := by
  rw [negativePath, negativePath, mark_neg]
  have he : -path δ (n + 1) - -mark (path δ n) =
      -(path δ (n + 1) - mark (path δ n)) := by ring
  rw [he, abs_neg]
  exact path_step hδ n

theorem negativePath_zero_exists {δ : ℝ} (hδ : 1 / 4 < δ) :
    ∃ n : ℕ, negativePath δ n = 0 := by
  obtain ⟨n, hn⟩ := path_zero_exists hδ
  exact ⟨n, by simp [negativePath, hn]⟩

end
end DeepThought.MarkTrap
