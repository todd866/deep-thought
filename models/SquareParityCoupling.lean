import Init

namespace DeepThought.SquareParityCoupling

def n : Nat := 100^63
def bias : Nat := 98^63
def total : Nat := 400*n

-- a is the first error, r the residual parity, x the first input bit.
def weight (linked a r x : Bool) : Nat :=
  (if a then 1 else 99) *
    (if linked then
       if r then (if x then 2*(n-bias) else 0) else (if x then 2*bias else 2*n)
     else if r then n-bias else n+bias)

def both (f : Bool → Nat) := f false + f true
def mass (l : Bool) (event : Bool → Bool → Bool → Bool) :=
  both fun a => both fun r => both fun x => if event a r x then weight l a r x else 0

theorem marginals :
    [true,false].all (fun l =>
      mass l (fun _ _ _ => true) == total &&
      mass l (fun _ _ x => x) == total/2 &&
      mass l (fun a _ x => xor a x) == total/2 &&
      [true,false].all (fun a => [true,false].all fun r =>
        both (weight l a r) == (if a then 1 else 99) * 2 * (if r then n-bias else n+bias)))
      = true := by decide +kernel

def wins (l : Bool) (f : Bool → Bool) :=
  mass l fun a r x => f (xor a x) == xor a r

theorem scores :
    wins false (fun _ => false) = 200*n + 2*98^64 ∧
    wins true id = total - 200*bias ∧
    wins false (fun _ => false) < wins true id ∧
    [true,false].all (fun l =>
      [true,false].all fun u => [true,false].all fun v =>
        decide (wins l (fun y => if y then v else u) ≤ wins l (fun y => l && y))) = true := by
  decide +kernel

theorem diagnostic :
    mass true (fun _ r x => r && !x) = 0 ∧
    mass false (fun _ r x => r && !x) = 100 * (n-bias) ∧
    0 < 100 * (n-bias) := by decide +kernel

end DeepThought.SquareParityCoupling
