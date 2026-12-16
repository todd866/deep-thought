import PhaseOptimal

/-! Integer certificates for two schedules selected by one prefix bit.
All phases are scaled by 37524, with error strictly below 759. -/
namespace DeepThought.PhaseAdaptive
open PhaseOptimal

def ok (w : List Int) (x y z a b c : Int) : Bool :=
  let h := norm w a b c
  decide (0 < h ∧ 1518*h ≤ a*x + b*y + c*z)

def abCheck : Bool :=
  [21252,-16272].all fun x => [31572,-5952].all fun y =>
    ([(0,1),(1,0),(-3,-2)] : List (Int × Int)).any fun t =>
      ok [1,2,0,1,-2,-3,2,-2,1] x y 0 t.1 t.2 0

def acCheck (z : Int) : Bool :=
  [31572,-5952].all fun y => [z,z-37524].all fun u =>
    (y == -5952 && u == -21936) ||
    ([(1,0),(1,-1),(-2,3),(2,-3)] : List (Int × Int)).any fun t =>
      ok [1,2,3,1,-2,-3,-4,1,1] y u 0 t.1 t.2 0

def bcCheck (z : Int) : Bool :=
  [21252,-16272].all fun x => [31572,-5952].all fun y =>
    [z,z-37524].all fun u =>
      (x == -16272 && y == -5952 && u == 15340) ||
      ([(0,1,0),(0,1,-1),(1,-1,0),(-1,1,0),(-7,2,3),(-1,2,-3)] :
        List (Int × Int × Int)).any fun t =>
        ok [1,3,3,1,-4,-1,-2,-1] x y u t.1 t.2.1 t.2.2

theorem lifts : (abCheck && acCheck 15340 && acCheck 15588 &&
    bcCheck 15340 && bcCheck 15588) = true := by decide +kernel

def adjusted (w : List Int) (a b c : Int) : Int :=
  let r : List Int := [0,-1,-1,-1,2,1,0,0,0,0]
  let xs := w ++ [0,0]
  let ys := [0] ++ w ++ [0]
  let zs := [0,0] ++ w
  ((((xs.zip ys).zip zs).zip r).map fun t =>
    Int.ofNat (a*t.1.1.1 + b*t.1.1.2 + c*t.1.2 - t.2).natAbs).sum

theorem high :
    norm [1,2,3,1,-2,-3,-4,1,1] 3 (-5) 0 = 62 ∧
    adjusted [1,2,3,1,-2,-3,-4,1,1] 3 (-5) 0 = 62 ∧
    3*(-5952:Int)-5*(-21936) = 759*(62+62)-2292 := by decide +kernel

theorem low :
    norm [1,3,3,1,-4,-1,-2,-1] (-7) 2 3 = 98 ∧
    adjusted [1,3,3,1,-4,-1,-2,-1] (-7) 2 3 = 94 ∧
    -7*(-16272:Int)+2*(-5952)+3*15340 = 759*(98+94)+2292 := by decide +kernel

end DeepThought.PhaseAdaptive
