import Std

/-! Common integer units after clearing denominators. The spin-flip
and spectral arguments establishing the hypotheses are external. -/
namespace DeepThought.SquareSpin

theorem fourth (u a b c d ta tb tc td : Int)
    (globalOdd : a+b+c+d+ta+tb+tc+td = 8*u)
    (hb : a+c+d+tb = 2*(u+b))
    (hc : a+b+d+tc = 2*(u+c))
    (hd : a+b+c+td = 2*(u+d)) :
    b+c+d+ta = 2*(u+a) := by
  omega

/-- a is purity at A, b sums the other singletons, c sums pairs
containing A, d sums pairs without A, f is BCD and g is full. -/
theorem certificate (u a b c d f g : Int)
    (siteA : u ≤ 2*a) (sites : 3*u ≤ 2*b)
    (same : 0 ≤ 4*u-4*a-2*b+2*c+2*f-2*g)
    (crossPairs : 0 ≤ 3*u-3*a+b-c-d-3*f)
    (crossTriple : 0 ≤ u+a-b-c+d-f) :
    12*g + (-u+2*b-4*d+8*f) ≤ 8*u := by
  omega

theorem ceiling (u weight purity : Int)
    (dual : 12*purity+weight ≤ 8*u)
    (component : 4*purity-2*u ≤ weight) :
    8*purity ≤ 5*u := by
  omega

end DeepThought.SquareSpin
