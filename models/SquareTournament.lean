import Std

/-! Signs on K4 and K5 after normalizing the first row of a skew matrix.
A bit in position j*(j-1)/2+i encodes the unordered pair i<j. -/
namespace DeepThought.SquareTournament

def bit (n i j : Nat) : Bool := n.testBit (j*(j-1)/2+i)

def balanced (n : Nat) : Bool :=
  [ (1,2), (1,3), (2,3) ].all fun (i,j) =>
    bit n i j == (bit n 0 i ^^ bit n 0 j)

def entry (n i j : Nat) : Int :=
  if i == j then 0 else
  let a := min i j
  let b := max i j
  let s : Int := if a == 0 then 1 else if bit n (a-1) (b-1) then -1 else 1
  if i < j then s else -s

def order (n : Nat) (vs : List Nat) : Bool :=
  vs.all fun i => vs.all fun j => vs.all fun k =>
    !(entry n i j == 1 && entry n j k == 1 && entry n k i == 1)

def gram (m : Nat → Nat → Int) (size : Nat) : Bool :=
  let vs := List.range 4
  vs.all fun i => vs.all fun j =>
    (vs.map fun k => m i k * m j k).sum == (if i == j then (size : Int) else 0)

def transCycle (i j : Nat) : Int :=
  if (i+j)%2 == 1 then entry 0 i j else 0

def pf (n a b c d : Nat) : Int :=
  entry n a b * entry n c d - entry n a c * entry n b d + entry n a d * entry n b c

def coeff (n : Nat) : Int :=
  (pf n 0 1 2 3)^2 + (pf n 0 1 2 4)^2 + (pf n 0 1 3 4)^2 +
    (pf n 0 2 3 4)^2 + (pf n 1 2 3 4)^2

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem signs : ((List.range 64).filter balanced).length = 8 := by decide +kernel

theorem four :
    ((List.range 8).filter fun n => order n (List.range 4)).length = 6 ∧
    ((List.range 8).all fun n => order n (List.range 4) || gram (entry n) 3) = true ∧
    gram transCycle 2 = true := by decide +kernel

theorem five :
    ((List.range 64).filter fun n => order n (List.range 5)).length = 24 ∧
    ((List.range 64).all fun n =>
      if order n (List.range 5) then coeff n == 5 else decide (13 ≤ coeff n)) = true := by
  decide +kernel

end DeepThought.SquareTournament
