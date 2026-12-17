import Std

/-! The four limiting event laws in quarter units. The passage from
Fisher information to rare-event payoffs is a separate analytic step. -/
namespace DeepThought.SquareShort

abbrev Event := Fin 4
abbrev Test := Event → Bool

def opposite (z : Event) : Event :=
  if z = 0 then 1 else if z = 1 then 0 else if z = 2 then 3 else 2

def count (q : Test) : Nat :=
  (if q 0 then 1 else 0) + (if q 1 then 1 else 0) +
  (if q 2 then 1 else 0) + (if q 3 then 1 else 0)

def yesMass (q : Test) (z : Event) : Nat :=
  count q + (if q (opposite z) then 1 else 0) - (if q z then 1 else 0)

theorem spread (q : Test) (x y : Event) : yesMass q x ≤ yesMass q y + 2 := by
  unfold yesMass
  have unit (e : Event) : (if q e then 1 else 0 : Nat) ≤ 1 := by
    split <;> omega
  have h₁ := unit (opposite x)
  have h₂ := unit y
  omega

/-- The first question can isolate at most one event. The second branch
targets can be chosen arbitrarily, even if an actual test isolates none. -/
theorem ceiling (q : Test) (yes no : Event) (first : Nat) (h : first ≤ 4)
    (valid : yesMass q no ≤ 4) :
    first + yesMass q yes + (4 - yesMass q no) ≤ 10 := by
  have := spread q yes no
  omega

theorem attained (z : Event) :
    let q : Test := fun e => decide (e = z)
    4 + yesMass q (opposite z) + (4 - yesMass q z) = 10 := by
  revert z
  decide

/-- Clear denominators in (5/2) f ≤ 1 - f/k with k = n 4^n. -/
theorem strictGap (a b k : Nat) (den : 0 < b)
    (bound : 5*a*k + 2*a ≤ 2*b*k) : 5*a < 2*b := by
  by_cases h : a = 0
  · omega
  · by_cases lt : 5*a < 2*b
    · exact lt
    · have := Nat.mul_le_mul_right k (Nat.le_of_not_gt lt)
      omega

end DeepThought.SquareShort
