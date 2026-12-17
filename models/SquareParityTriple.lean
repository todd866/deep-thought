import Init

namespace DeepThought.SquareParityTriple

def pair (k : Nat) := k * (k-1)
def triple (k : Nat) := pair k * (k-2)

/-- Both integer-scaled inequalities at every possible count. -/
def bounds (k : Nat) : Bool :=
  decide (63*k + triple k ≤ 63*(k%2) + 63*pair k) &&
  decide (3*(k%2) + 3*pair k ≤ 3*k + 2*triple k)

theorem allCounts : (List.range 65).all bounds = true := by decide +kernel

def totals (law : List (Nat × Nat)) (f : Nat → Nat) :=
  (law.map fun kw => kw.2 * f kw.1).sum

/-- Weights are in millionths. The first three falling factorial
moments correspond to the independent one percent law. -/
def witness (law : List (Nat × Nat)) (odd : Nat) : Prop :=
  (law.all fun kw => decide (kw.1 ≤ 64)) = true ∧
  totals law (fun _ => 1) = 1000000 ∧ totals law id = 640000 ∧
  totals law pair = 403200 ∧ totals law triple = 249984 ∧
  totals law (fun k => k%2) = odd

theorem low :
    witness [(0,559647),(1,240768),(2,199584),(64,1)] 240768 ∧
    63*640000 + 249984 = 63*240768 + 63*403200 := by
  unfold witness
  decide +kernel

theorem high :
    witness [(0,519936),(1,361792),(2,76608),(3,41664)] 403456 ∧
    3*403456 + 3*403200 = 3*640000 + 2*249984 := by
  unfold witness
  decide +kernel

end DeepThought.SquareParityTriple
