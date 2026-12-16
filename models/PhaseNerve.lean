import PhasePhrase

/-! Finite certificates at scaled tolerance 1/3. Each seed supplies one
nine-entry reference. A waiver drops one constraint everywhere. -/
namespace DeepThought.PhaseNerve
open PhasePhrase

def misses (q : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | x :: xs, a :: as' =>
    let r := (3*x + 3*q - q*a) % (3*q)
    let rest := (misses q xs as').map Nat.succ
    if q < r && r < 2*q then 0 :: rest else rest

def failures (q : Nat) (v : List Nat) : List (List Nat) :=
  (four [0,1,2]).map fun seed => misses q v (orbit seed 5)

def classes (q : Nat) (v : List Nat) : Bool × List Nat :=
  let fs := failures q v
  (fs.contains [], (List.range 9).filter (fun i => fs.contains [i]))

def next (c d : Nat) : List Nat → List Nat
  | [a,b,x,y] => [b,x,y,(a+b+c*x+d*y)%7]
  | _ => []

def read (c d : Nat) (v : List Nat) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let w := next c d v
    w.getLast! :: read c d w n

def sample (c d : Nat) := read c d [0,0,2,6] 9

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem cone :
    classes 7 (sample 1 1) = (false,[0,1,3,4,5,6,7,8]) := by decide +kernel

theorem sphere :
    classes 7 (sample 5 1) = (false,[0,1,2,3,4,5,6,7,8]) := by decide +kernel

theorem simplex :
    (classes 7 (sample 1 5)).1 = true := by decide +kernel

theorem first_sphere :
    classes 20 [7,13,13,13,6,5,17,1,9] = (false,[0,1,2,3,4,5,6,7,8]) := by
  decide +kernel

end DeepThought.PhaseNerve
