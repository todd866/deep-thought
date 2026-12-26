import Mathlib
namespace DeepThought.LockEnvelope
open MeasureTheory DeepThought.LockTail
variable {X : Type*} (F : X → X) (G : Set X)

theorem nested (n : ℕ) : run F G (n+1) ⊆ run F G n := by
  induction n with
  | zero => exact fun _ h => h.1
  | succ n ih => exact fun _ h => ⟨h.1, ih h.2⟩

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (pres : MeasurePreserving F μ μ) (mg : MeasurableSet G)

theorem decreasing (n : ℕ) :
    μ.real (entry F G (n+1)) ≤ μ.real (entry F G n) := by
  refine measureReal_mono ?_
  exact fun _ h => ⟨nested F G n h.1, h.2⟩

include pres mg in
theorem envelope (n j : ℕ) :
    max 0 (μ.real (run F G (n+1)) - j * μ.real (entry F G n)) ≤
      μ.real (run F G (n+1+j)) ∧
    μ.real (run F G (n+1+j)) ≤ μ.real (run F G (n+1)) := by
  refine ⟨max_le measureReal_nonneg ?_, ?_⟩
  · induction j with
    | zero => simp
    | succ j ih =>
      have e := splitMass F G pres mg (n+1+j)
      have b := antitone_nat_of_succ_le (f := fun i => μ.real (entry F G i)) (decreasing F G (μ := μ))
        (show n ≤ n+1+j by omega)
      rw [← Nat.add_assoc, Nat.cast_succ]
      linarith
  · exact antitone_nat_of_succ_le (f := fun i => μ.real (run F G i)) (fun i => measureReal_mono (μ := μ)
      (nested F G i)) (Nat.le_add_right _ _)

theorem adjacent (m j : ℕ) (a b : ℝ) (lo : m*b ≤ a) (hi : a ≤ (m+1)*b) :
    ((m+1)*b-a) * max 0 ((m:ℝ)-j) + (a-m*b) * max 0 ((m:ℝ)+1-j) =
      max 0 (a-j*b) := by
  have hb : 0 ≤ b := by linarith
  by_cases h : j ≤ m
  · have hj : (j:ℝ) ≤ m := by exact_mod_cast h
    rw [max_eq_right (by linarith : (0:ℝ) ≤ m-j),
        max_eq_right (by linarith : (0:ℝ) ≤ m+1-j),
        max_eq_right (by nlinarith : 0 ≤ a-j*b)]
    ring
  · have hj : (m:ℝ)+1 ≤ j := by exact_mod_cast (show m+1 ≤ j by omega)
    rw [max_eq_left (by linarith : (m:ℝ)-j ≤ 0),
        max_eq_left (by linarith : (m:ℝ)+1-j ≤ 0),
        max_eq_left (by nlinarith : a-j*b ≤ 0)]
    ring
end DeepThought.LockEnvelope
