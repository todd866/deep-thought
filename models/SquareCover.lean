import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! Intermediate-value obstruction on a two-sheeted record loop. -/
namespace DeepThought.SquareCover

theorem cross (g : ℝ → ℝ) (hc : ContinuousOn g (Set.Icc 0 1))
    (flip : g 1 = -g 0) : ∃ t ∈ Set.Icc (0 : ℝ) 1, g t = 0 := by
  rcases le_total (g 0) 0 with h|h
  · exact intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc
      (show (0:ℝ) ∈ Set.Icc (g 0) (g 1) from ⟨h, by linarith⟩)
  · exact intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1) hc
      (show (0:ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨by linarith, h⟩)

theorem no_section {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (record : ℝ → X) (closed : record 1 = record 0)
    (path : ContinuousOn record (Set.Icc 0 1))
    (test : ℝ → Y → ℝ) (joint : Continuous (fun p : ℝ × Y => test p.1 p.2))
    (reverse : ∀ y, test 1 y = -test 0 y) :
    ¬ ∃ s : X → Y, Continuous s ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, test t (s (record t)) ≠ 0 := by
  rintro ⟨s,hs,valid⟩
  have hc : ContinuousOn (fun t => test t (s (record t))) (Set.Icc 0 1) :=
    joint.comp_continuousOn (continuousOn_id.prodMk (hs.comp_continuousOn path))
  obtain ⟨t,ht,h⟩ := cross _ hc (by simp only [closed, reverse])
  exact valid t ht h

theorem blind {Y : Type} [TopologicalSpace Y] (a b : ℝ → Y)
    (ha : ContinuousOn a (Set.Icc 0 1)) (hb : ContinuousOn b (Set.Icc 0 1))
    (start : a 1 = b 0) (finish : b 1 = a 0)
    (f : Y → ℝ) (hf : Continuous f) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, f (a t) = f (b t) := by
  obtain ⟨t,ht,h⟩ := cross _
    ((hf.comp_continuousOn ha).sub (hf.comp_continuousOn hb))
    (by simp [start,finish])
  exact ⟨t,ht,sub_eq_zero.mp h⟩

end DeepThought.SquareCover
