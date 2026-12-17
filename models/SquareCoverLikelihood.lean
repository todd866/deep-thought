import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
namespace DeepThought.SquareCoverLikelihood

/-- Twice the joint mass of the observed event and the specified parity.
For nonempty lists this equals its conditional probability under fair bits. -/
def likelihood : List (ℝ × ℝ) → Bool → ℝ
  | [], b => if b then 0 else 2
  | (x,y) :: xs, b => (x * likelihood xs b + y * likelihood xs (!b)) / 2

def avg (p : ℝ × ℝ) := (p.1+p.2)/2
def gap (p : ℝ × ℝ) := (p.1-p.2)/2

theorem product (xs : List (ℝ × ℝ)) (b : Bool) :
    likelihood xs b = (xs.map avg).prod +
      (if b then -1 else 1) * (xs.map gap).prod := by
  induction xs generalizing b with
  | nil => cases b <;> simp [likelihood]; ring
  | cons p xs ih =>
    obtain ⟨x,y⟩ := p
    rw [likelihood, ih, ih]
    cases b <;> simp [avg, gap] <;> ring

theorem blind (xs : List (ℝ × ℝ)) (a : ℝ) (h : (a,a) ∈ xs) :
    likelihood xs false = likelihood xs true := by
  have hz : (xs.map gap).prod = 0 := by
    induction xs with
    | nil => simp at h
    | cons p xs ih =>
      rcases List.mem_cons.mp h with he|he
      · subst p; simp [gap]
      · simp [ih he]
  simp [product, hz]

theorem grid (x : ℝ) :
    let p := (min 1 (2*(1-x)), max 0 (1-2*x))
    avg p = 1-x ∧ gap p = min x (1-x) := by
  dsimp [avg,gap]
  rcases le_total x (1-x) with h|h
  · rw [min_eq_left (by linarith : (1:ℝ) ≤ 2*(1-x)),
        max_eq_right (by linarith : (0:ℝ) ≤ 1-2*x), min_eq_left h]
    constructor <;> ring
  · rw [min_eq_right (by linarith : 2*(1-x) ≤ (1:ℝ)),
        max_eq_left (by linarith : 1-2*x ≤ (0:ℝ)), min_eq_right h]
    constructor <;> ring

end DeepThought.SquareCoverLikelihood
end
