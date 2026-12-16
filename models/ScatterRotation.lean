import ScatterShell
import Mathlib.Topology.Homotopy.Basic

/-! Move between two sign assignments on a fixed mass shell. A changed
coordinate transfers its squared amplitude through the second sequence.
Every unchanged coordinate stays fixed. -/
namespace DeepThought.ScatterRotation
open ScatterShell
noncomputable section

def signed (μ : Scalar) (b : ℕ → Bool) : Scalar :=
  fun n => if b n then -μ n else μ n

def turn (μ : Scalar) (b c : ℕ → Bool) (t : unitInterval) : Pair :=
  (fun n => if b n = c n then signed μ b n else (1 - 2*t.val) * signed μ b n,
   fun n => if b n = c n then 0 else Real.sqrt (4*t.val*(1-t.val)) * μ n)

theorem start (μ : Scalar) (b c : ℕ → Bool) : turn μ b c 0 = (signed μ b, 0) := by
  apply Prod.ext <;> funext n <;> simp [turn]

theorem finish (μ : Scalar) (b c : ℕ → Bool) : turn μ b c 1 = (signed μ c, 0) := by
  apply Prod.ext <;> funext n <;> cases hb : b n <;> cases hc : c n <;>
    norm_num [turn, signed, hb, hc]

theorem continuous_turn (μ : Scalar) (b c : ℕ → Bool) : Continuous (turn μ b c) := by
  unfold turn
  apply Continuous.prodMk <;> apply continuous_pi <;> intro n <;>
    by_cases h : b n = c n <;> simp only [h, ↓reduceIte] <;> fun_prop

theorem signed_sq (μ : Scalar) (b : ℕ → Bool) (n : ℕ) :
    (signed μ b n)^2 = (μ n)^2 := by
  unfold signed
  split <;> simp

/-- The two entries at each index share a fixed squared amplitude. -/
theorem cell (μ : Scalar) (b c : ℕ → Bool) (t : unitInterval) (n : ℕ) :
    ((turn μ b c t).1 n)^2 + ((turn μ b c t).2 n)^2 = (μ n)^2 := by
  by_cases h : b n = c n
  · simp [turn, h, signed_sq]
  · have pos : 0 ≤ 4*t.val*(1-t.val) :=
      mul_nonneg (mul_nonneg (by norm_num) t.property.1) (sub_nonneg.mpr t.property.2)
    simp only [turn, h, ↓reduceIte, mul_pow, signed_sq, Real.sq_sqrt pos]
    ring

theorem mem {μ : Scalar} (h : ScatterShell.Finite μ) (b c : ℕ → Bool) (t : unitInterval) :
    turn μ b c t ∈ shell (mass μ) := by
  have hs : HasSum (fun n => ((turn μ b c t).1 n)^2 + ((turn μ b c t).2 n)^2) (mass μ) := by
    simp only [cell]
    exact Summable.hasSum h
  have left : ScatterShell.Finite (turn μ b c t).1 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_right (sq_nonneg _)) hs.summable
  have right : ScatterShell.Finite (turn μ b c t).2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _)) hs.summable
  exact ⟨left, right, (Summable.tsum_add left right).symm.trans hs.tsum_eq⟩

theorem bound (μ : Scalar) (b c : ℕ → Bool) (t : unitInterval) (n : ℕ) :
    |((turn μ b c t).1 n)^2 - (μ n)^2| ≤ if b n = c n then 0 else (μ n)^2 := by
  by_cases h : b n = c n
  · simp [turn, h, signed_sq]
  · rw [ite_eq_right h]
    have eq := cell μ b c t n
    have left := sq_nonneg ((turn μ b c t).1 n)
    have right := sq_nonneg ((turn μ b c t).2 n)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end DeepThought.ScatterRotation
