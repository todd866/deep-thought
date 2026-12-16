import ScatterTriple

/-! Check the infinite total and both scans as the middle radius varies.
All changes in squared amplitude are confined to three pairs. -/
namespace DeepThought.ScatterTripleBudget
open ScatterCube ScatterScans ScatterTriple ScatterSplit
open ScatterTolerance (μ barrier)
open ScatterShell (mass)
noncomputable section

variable {p : Cube} {k : ℕ} {r : ℝ}

theorem scan (hr : r ∈ Set.Icc 0 (turnLoad p k)) (z : Circle) (i : ℕ) :
    changeIn p (triple p k r z) i + out (triple p k r z) i =
      (if i = k then high p k - r else 0) - (if i = k+2 then high p k - r else 0) := by
  by_cases l : i = k
  · subst i
    rw [(left hr.2 z).1, (left hr.2 z).2, ite_eq_left rfl, ite_eq_right (by omega)]
    unfold turnLoad high
    ring
  rw [ite_eq_right l]
  by_cases m : i = k+2
  · subst i
    rw [(middle p k hr.1 z).1, (middle p k hr.1 z).2, ite_eq_left rfl]
    linarith [congrArg (fun x : ℝ => r*x) (ScatterLoads.unit z)]
  rw [ite_eq_right m]
  by_cases u : i = k+4
  · subst i
    rw [(right p k r z).1, (right p k r z).2]
    ring
  rw [(elsewhere p r z l m u).1, (elsewhere p r z l m u).2, add_zero, sub_zero]

theorem conserved (hr : r ∈ Set.Icc 0 (turnLoad p k)) (z : Circle) :
    triple p k r z ∈ ScatterShell.shell (mass (μ p)) := by
  let v := triple p k r z
  let d := (high p k - r)/2
  have h : HasSum (fun i => (v.1 i)^2 + (v.2 i)^2) (mass (μ p)) := by
    have base : HasSum (fun i => (μ p i)^2) (mass (μ p)) :=
      Summable.hasSum (means_finite (budget p).1.1)
    have a := (base.add (hasSum_ite_eq k d)).sub (hasSum_ite_eq (k+2) d)
    rw [add_sub_cancel_right] at a
    refine a.congr_fun (fun i => ?_)
    have e := scan hr z i
    unfold changeIn out barrier at e
    unfold v d
    split_ifs at * <;> linarith
  have l : ScatterShell.Finite v.1 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_right (sq_nonneg _)) h.summable
  have u : ScatterShell.Finite v.2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _)) h.summable
  exact ⟨l, u, (Summable.tsum_add l u).symm.trans h.tsum_eq⟩

theorem second (hr : r ∈ Set.Icc 0 (turnLoad p k)) (z : Circle) (i : ℕ) :
    |changeIn p (triple p k r z) (i+2) + out (triple p k r z) i| ≤ low p k := by
  have sm := small p k
  have hp := positive p (k+4)
  have hz : 0 ≤ r * (z : ℂ).im^2 := mul_nonneg hr.1 (sq_nonneg _)
  have hw : r * (z : ℂ).im^2 ≤ turnLoad p k := by
    apply le_trans _ hr.2
    exact mul_le_of_le_one_right hr.1 (by linarith [ScatterLoads.unit z, sq_nonneg (z : ℂ).re])
  by_cases l : i = k
  · subst i
    rw [(middle p k hr.1 z).1, (left hr.2 z).2]
    have e : r * (z : ℂ).re^2 + r * (z : ℂ).im^2 = r := by
      rw [← mul_add, ScatterLoads.unit, mul_one]
    unfold turnLoad low high at *
    apply abs_le.mpr
    constructor <;> linarith
  by_cases m : i = k+2
  · subst i
    rw [(right p k r z).1, (middle p k hr.1 z).2]
    unfold turnLoad low at *
    apply abs_le.mpr
    constructor <;> linarith
  by_cases u : i = k+4
  · subst i
    rw [(elsewhere p r z (k := k) (i := k+4+2) (by omega) (by omega) (by omega)).1,
      (right p k r z).2, zero_add, abs_of_pos hp]
    exact sm
  rw [(elsewhere p r z l m u).2, add_zero]
  by_cases j : i+2 = k
  · rw [j, (left hr.2 z).1, abs_neg, abs_of_pos hp]
    exact sm
  rw [(elsewhere p r z j (by omega) (by omega)).1, abs_zero]
  exact (low_pos p k).le

theorem head (hr : r ∈ Set.Icc 0 (turnLoad p k)) (z : Circle) :
    |changeIn p (triple p k r z) 0 + changeIn p (triple p k r z) 1| ≤ low p k := by
  have sm := small p k
  have hp := positive p (k+4)
  by_cases a : 0 = k
  · rw [(elsewhere p r z (k := k) (i := 1) (by omega) (by omega) (by omega)).1,
      a, (left hr.2 z).1, add_zero, abs_neg, abs_of_pos hp]
    exact sm
  rw [(elsewhere p r z a (by omega) (by omega)).1, zero_add]
  by_cases b : 1 = k
  · rw [b, (left hr.2 z).1, abs_neg, abs_of_pos hp]
    exact sm
  rw [(elsewhere p r z b (by omega) (by omega)).1, abs_zero]
  exact (low_pos p k).le

theorem fits {α β : ℝ} (hr : r ∈ Set.Icc 0 (turnLoad p k)) (ha : high p k - r ≤ α)
    (hb : low p k ≤ β) (z : Circle) : put (seed p) (triple p k r z) ∈ both p α β := by
  refine admit (conserved hr z) (fun i => ?_) ((head hr z).trans hb)
    (fun i => (second hr z i).trans hb)
  rw [scan hr z]
  have hr' := hr.2
  have hd := diff p k
  have hl := low_pos p k
  apply abs_le.mpr
  split_ifs <;> constructor <;> linarith

end
end DeepThought.ScatterTripleBudget
