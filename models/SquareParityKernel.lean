import Init

namespace DeepThought.SquareParityKernel

-- Multiplicative recurrence for binomial coefficients.
def binom (k : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => binom k j * (k-j) / (j+1)

abbrev Pairs := List (Nat × Nat)

def moment (law : Pairs) (j : Nat) : Nat :=
  law.foldl (fun z p => z + p.2 * binom p.1 j) 0

-- Evaluate signed coefficients in the Newton basis, adding parity to
-- the negative side. Equality is required wherever the law has mass.
def compareAt (terms : Pairs) (den k : Nat) (upper tight : Bool) : Bool :=
  let rec go (j a b : Nat) : Pairs → Bool
    | [] => if tight then a == b else if upper then decide (b ≤ a) else decide (a ≤ b)
    | (u,v)::rest =>
      let t := binom k j
      go (j+1) (a+u*t) (b+v*t) rest
  go 0 0 (den*(k%2)) terms

def check (r : Nat) (upper : Bool) (scale den odd : Nat) (law terms : Pairs) : Bool :=
  scale != 0 && den != 0 && terms.length == r+1 &&
  law.all (fun p => decide (p.1 ≤ 64) &&
    (p.2 == 0 || compareAt terms den p.1 upper true)) &&
  (List.range (r+1)).all (fun j =>
    moment law j * 100^j == scale * binom 64 j) &&
  law.foldl (fun z p => z + p.2 * (p.1%2)) 0 == odd &&
  (List.range 65).all (fun k => compareAt terms den k upper false)

end DeepThought.SquareParityKernel

namespace DeepThought.SquareParityKernel

-- One-bit errors give a small known-good upper certificate. Corrupt
-- the odd mass, the contact polynomial, the inequality sign and the law.
theorem controls :
    check 1 true 100 1 64 [(0,36),(1,64)] [(0,0),(1,0)] = true ∧
    check 1 true 100 1 63 [(0,36),(1,64)] [(0,0),(1,0)] = false ∧
    check 1 true 100 1 64 [(0,36),(1,64)] [(0,0),(2,0)] = false ∧
    check 1 false 100 1 64 [(0,36),(1,64)] [(0,0),(1,0)] = false ∧
    check 1 true 100 1 63 [(0,37),(1,63)] [(0,0),(1,0)] = false := by
  decide +kernel

end DeepThought.SquareParityKernel
