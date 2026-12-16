import Std

/-! Census of four-vertex induced Hamming graphs after the two
necessary row constraints in SQUARE_PATH.md. Cell 3*i+j codes (i,j). -/
namespace DeepThought.SquarePath

def choose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, x::xs => ((choose n xs).map (x :: ·)) ++ choose (n+1) xs

def rowSize (s : List Nat) (i : Nat) : Nat :=
  (s.filter fun x => x / 3 == i).length

def allowed (s : List Nat) : Bool :=
  let singles := s.filter fun x => rowSize s (x / 3) == 1
  [0,1,2].all (fun i => rowSize s i <= 2) &&
    singles.all fun x => singles.all fun y => x == y || x % 3 != y % 3

def degree (s : List Nat) (x : Nat) : Nat :=
  (s.filter fun y => x != y && (x / 3 == y / 3 || x % 3 == y % 3)).length

def shape (s : List Nat) : List Nat :=
  [0,1,2,3].map fun d => (s.filter fun v => degree s v == d).length

def shapes : List (List Nat) :=
  ((choose 4 (List.range 9)).filter allowed).map shape

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem census : (choose 4 (List.range 9)).length = 126 ∧
    shapes.length = 81 ∧ shapes.count [0,0,4,0] = 9 ∧
    shapes.count [0,2,2,0] = 36 ∧ shapes.count [1,2,1,0] = 36 := by
  decide +kernel

theorem examples : shape [0,1,3,4] = [0,0,4,0] ∧
    shape [0,1,3,7] = [0,2,2,0] ∧ shape [0,1,3,8] = [1,2,1,0] := by
  decide +kernel

end DeepThought.SquarePath
