/-! Integer separation certificates. Denominator 594, box radius 24/594. -/
namespace DeepThought.PhaseOptimal

def norm (w : List Int) (a b c : Int) : Int :=
  let xs := w ++ [0,0]
  let ys := [0] ++ w ++ [0]
  let zs := [0,0] ++ w
  (((xs.zip ys).zip zs).map fun t =>
    Int.ofNat (a*t.1.1 + b*t.1.2 + c*t.2).natAbs).sum

def cert (w : List Int) (x y z a b c : Int) : Bool :=
  let h := norm w a b c
  decide (0 < h ∧ 24*h ≤ a*x+b*y+c*z)

def two (w : List Int) (x y : Int) : Bool :=
  [x,x-594].all fun u => [y,y-594].all fun v =>
    ([(0,1),(1,0),(-3,-2),(1,-1),(-2,3),(2,-3)] : List (Int × Int)).any
      fun t => cert w u v 0 t.1 t.2 0

theorem ab : two [1,2,0,1,-2,-3,2,-2,1] 336 501 = true := by decide +kernel
theorem ac : two [1,2,3,1,-2,-3,-4,1,1] 501 244 = true := by decide +kernel

def three : Bool :=
  [336,-258].all fun x => [501,-93].all fun y => [244,-350].all fun z =>
    ([(0,1,0),(0,1,-1),(1,-1,0),(-1,1,0),(-7,2,3),(-1,2,-3)] :
        List (Int × Int × Int)).any fun t =>
      cert [1,3,3,1,-4,-1,-2,-1] x y z t.1 t.2.1 t.2.2

theorem bc : three = true := by decide +kernel
end DeepThought.PhaseOptimal
