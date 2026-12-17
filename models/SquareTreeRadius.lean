import SquarePhaseReadout

/-! A closed branch includes its endpoints. Crossing one fold hides a cut. -/
namespace DeepThought.SquareTreeRadius
open Real SquarePhaseReadout

theorem closed_branch {d u v : ℝ} (hd : d ≠ π/2)
    (hu : d+u ∈ Set.Icc (0 : ℝ) π) (hv : d+v ∈ Set.Icc (0 : ℝ) π)
    (bu : |u| ≤ |d-π/2|) (bv : |v| ≤ |d-π/2|)
    (eq : payoff (d+u) = payoff (d+v)) : u = v := by
  rcases (collision hu hv).mp eq with h | h
  · linarith
  · rcases lt_or_gt_of_ne hd with lo | hi
    · rw [abs_of_nonpos (by linarith : d-π/2 ≤ 0)] at bu bv
      linarith [(abs_le.mp bu).2, (abs_le.mp bv).2]
    · rw [abs_of_nonneg (by linarith : 0 ≤ d-π/2)] at bu bv
      linarith [(abs_le.mp bu).1, (abs_le.mp bv).1]

theorem reflected (t : ℝ) : payoff (π/2+t) = payoff (π/2-t) := by
  unfold payoff
  rw [show (π/2-t-π/2)/2 = -((π/2+t-π/2)/2) by linarith, cos_neg]

theorem hidden_cut {V W : Type} (edge : V → V → Prop)
    (f : V → V → ℝ → W) (x b : V → ℝ)
    (fold : ∀ i j, edge i j → b i ≠ b j →
      ∀ t, f i j (x j - x i + t) = f i j (x j - x i - t)) :
    ∀ i j, edge i j →
      f i j ((x j + b j) - (x i + b i)) = f i j ((x j - b j) - (x i - b i)) := by
  intro i j e
  by_cases h : b i = b j
  · congr 1; linarith
  · rw [show x j + b j - (x i + b i) = x j - x i + (b j - b i) by linarith,
        show x j - b j - (x i - b i) = x j - x i - (b j - b i) by linarith]
    exact fold i j e h _

end DeepThought.SquareTreeRadius
