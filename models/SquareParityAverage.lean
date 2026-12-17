import SquareParityMask

namespace DeepThought.SquareParityAverage
open DeepThought.SquareParityMask DeepThought.SquareParityCoupling
open DeepThought.SquareParityXor Finset

/-- Each independent error has one flip ticket and 99 keep tickets. -/
def draw : ℕ → (Bool → ℕ) → ℕ
  | 0, f => f false
  | k+1, f => draw k (fun b => 99*f b + f (!b))

def counts : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | k+1 =>
    let c := counts k
    (99*c.1+c.2, c.1+99*c.2)

theorem collapse (k : ℕ) (f : Bool → ℕ) :
    draw k f = (counts k).1 * f false + (counts k).2 * f true := by
  induction k generalizing f with
  | zero => simp [draw,counts]
  | succ k ih =>
    rw [draw, ih, counts]
    simp only [Bool.not_false, Bool.not_true]
    ring

theorem residual : 2*(counts 63).1 = n+bias ∧ 2*(counts 63).2 = n-bias ∧
    (counts 63).1 + (counts 63).2 = n := by decide +kernel

theorem cells :
    [false,true].all (fun l => [false,true].all (fun a =>
      [false,true].all fun r =>
        both (weight l a r) == (if a then 1 else 99) * 4 *
          (if r then (counts 63).2 else (counts 63).1))) = true := by decide +kernel

/-- Conditional probability numerator for the first input bit, with
common denominator 2*(n+bias). -/
def inputTickets (l r x : Bool) : ℕ :=
  if l then
    if r then (if x then 2*(n+bias) else 0)
    else if x then 2*bias else 2*n
  else n+bias

theorem generate :
    [false,true].all (fun l => [false,true].all (fun r =>
      both (inputTickets l r) == 2*(n+bias) &&
      [false,true].all (fun a => [false,true].all fun x =>
        weight l a r x * (2*(n+bias)) == (if a then 1 else 99) * 4 *
          (if r then (counts 63).2 else (counts 63).1) * inputTickets l r x))) = true := by
  decide +kernel

/-- The random seed selects a full assignment and decision rule before
the uniform input tail and the table cell are drawn. -/
theorem average {I : Type} [Fintype I] (p : I → ℝ)
    (pos : ∀ i, 0 ≤ p i) (totalMass : ∑ i, p i = 1)
    (err : I → Bool → Bool → Bool → Tail) (l : Bool)
    (f : I → Tail → Bool → Bool) :
    (∑ i, p i * (↑(∑ w, mass l (fun a r x =>
      f i (toggle (err i a r x) w) (xor a x) == xor a r)) : ℝ)) ≤
       (↑(Fintype.card Tail * wins l (fun y => l && y)) : ℝ) := by
  have h (i : I) := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (tail_bound (err i) l (f i))) (pos i)
  have a := sum_le_sum (s := univ) (fun i _ => h i)
  rw [← sum_mul, totalMass, one_mul] at a
  exact a

end DeepThought.SquareParityAverage
