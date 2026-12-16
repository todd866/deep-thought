import MarkInterval
import MarkConservative

/-! One exact disturbance threshold, including the endpoint. Above it,
every starting state can be brought to zero at the same finite time. -/
namespace DeepThought.MarkThreshold
open MarkInterval MarkTrap MarkRecurrence MarkWrite MeasureTheory
noncomputable section

theorem stays {r : ℝ} (hr : r ≤ 1/4) (b : Bool) {n : ℕ} {x : Memory}
    (h : x ∈ visit hold r (written b) n) :
    if b then 1/4 ≤ x.val else x.val ≤ -1/4 := by
  induction n generalizing x with
  | zero =>
    change x = written b at h
    rw [h,encoded]
    cases b <;> norm_num
  | succ n ih =>
    obtain ⟨y,hy,d⟩ := h
    have p := ih hy
    change dist x (hold y) < r at d
    rw [Subtype.dist_eq,Real.dist_eq] at d
    change |x.val - mark y.val| < r at d
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at p ⊢
    · linarith [(abs_lt.mp d).2,mark_negative p]
    · linarith [(abs_lt.mp d).1,mark_positive p]

theorem persists {r : ℝ} (hr : r ≤ 1/4) : Durable hold.toEquiv r written := by
  intro n
  refine ⟨fun x => decide (0 ≤ x.val),fun b y h => ?_⟩
  have d := stays hr b (n := n) (x := y) h
  cases b <;> simp at d ⊢ <;> linarith

theorem no_recurrence : ¬ Recurrent hold := by
  intro h
  exact common_blank (g := hold.toEquiv) h (by norm_num : (0:ℝ) < 1/4) blank written writing
    (persists le_rfl)

theorem no_full_law (μ : Measure Memory) [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ] :
    ¬ MeasurePreserving hold μ μ :=
  fun law => no_recurrence (MarkConservative.recurrent hold.continuous law.conservative)

theorem shrink {s r : ℝ} (hs : 1/4 < s) (hr : s < r) (x : Memory) (n : ℕ) :
    ∃ y ∈ visit hold r x n, |y.val| ≤ path s n := by
  induction n with
  | zero =>
    refine ⟨x,rfl,?_⟩
    simpa [path] using (abs_le.mpr x.property)
  | succ n ih =>
    obtain ⟨y,h,hb⟩ := ih
    let a := path s (n+1)
    have lo : 0 ≤ a := path_nonneg _ _
    have hi : a ≤ 1 := path_le_one hs.le _
    have hm : |mark y.val| ≤ mark (path s n) := by
      rw [show mark (path s n) = √(path s n) by simp [mark,path_nonneg]]
      have eq : |mark y.val| = √|y.val| := by
        rcases le_total 0 y.val with e|e
        · simp [mark,e,abs_of_nonneg]
        · rw [abs_of_nonpos e,abs_of_nonpos (mark_nonpos e)]
          rw [mark_eq_diff,Real.sqrt_eq_zero_of_nonpos e]
          ring
      rw [eq]
      exact Real.sqrt_le_sqrt hb
    have bound : |mark y.val| ≤ a + s := by
      have err : -s ≤ a - mark (path s n) := (abs_le.mp (path_step hs n)).1
      linarith
    let z := max (-a) (min a (mark y.val))
    have hz : |z| ≤ a :=
      abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
    have mem := abs_le.mp (hz.trans hi)
    refine ⟨⟨z,mem⟩,⟨y,h,?_⟩,hz⟩
    change dist (⟨z,mem⟩ : Memory) (hold y) < r
    rw [Subtype.dist_eq,Real.dist_eq]
    change |z - mark y.val| < r
    obtain ⟨l,u⟩ := abs_le.mp bound
    unfold z
    rcases le_total (mark y.val) (-a) with e|e
    · rw [max_eq_left ((min_le_right _ _).trans e)]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rw [max_eq_right (le_min (by linarith) e)]
      rcases le_total a (mark y.val) with j|j
      · rw [min_eq_left j]
        exact abs_lt.mpr ⟨by linarith,by linarith⟩
      · rw [min_eq_right j,sub_self,abs_zero]
        linarith

theorem erase {r : ℝ} (hr : 1/4 < r) :
    ∃ n, ∀ x : Memory, blank ∈ visit hold r x n := by
  obtain ⟨s,hs,h⟩ := exists_between hr
  obtain ⟨n,he⟩ := path_zero_exists hs
  refine ⟨n,fun x => ?_⟩
  obtain ⟨y,hy,ey⟩ := shrink hs h x n
  rw [he,abs_nonpos_iff] at ey
  exact (show y = blank from Subtype.ext ey) ▸ hy

theorem sharp (r : ℝ) : Durable hold.toEquiv r written ↔ r ≤ 1/4 := by
  refine ⟨fun h => le_of_not_gt (fun e => ?_),persists⟩
  obtain ⟨n,hn⟩ := erase e
  obtain ⟨read,hread⟩ := h n
  exact Bool.false_ne_true ((hread false blank (hn _)).symm.trans (hread true blank (hn _)))

end
end DeepThought.MarkThreshold
