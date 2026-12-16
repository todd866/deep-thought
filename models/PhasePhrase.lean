/-! Exhaustion for the normalized ternary exclusion problem. -/
namespace DeepThought.PhasePhrase

def four (alphabet : List Nat) : List (List Nat) :=
  alphabet.flatMap fun a => alphabet.flatMap fun b =>
    alphabet.flatMap fun c => alphabet.map fun d => [a,b,c,d]

def extend (xs : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let y := xs.sum % 3
    y :: extend (xs.tail ++ [y]) n

def avoids : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => x != y && avoids xs ys
  | _, _ => false

def possible (tail : List Nat) : Bool :=
  (four [1,2]).any fun xs => avoids (extend xs tail.length) tail

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem through_eight :
    (four [0,1,2]).all possible = true := by decide +kernel

def allowed (eighth third : Nat) : Bool :=
  let a := 3 * eighth
  let b := 8 * third
  let d := (a + 24 - b) % 24
  d ≤ 8 || 16 ≤ d

def fits : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => allowed x y && fits xs ys
  | _, _ => false

def orbit (xs : List Nat) (n : Nat) : List Nat := xs ++ extend xs n

def stream : List Nat := [3,3,5,3,6,1,7,1,7]

theorem ninth_fails :
    (four [0,1,2]).any (fun xs => fits stream (orbit xs 5)) = false := by
  decide +kernel

end DeepThought.PhasePhrase
