/-! Integer replay. Multiply the whole experiment by p/16 turns. -/
namespace DeepThought.PhaseTen

def run (c a b x d : Int) : List Int → List Int → List Int
  | p :: ps, e :: es =>
    let y := a + b + c*x + d + p
    (y + e) :: run c b x d y ps es
  | _, _ => []

def pulses : List Int := [0,0,0,0,0,0,16,16,-16,0]
def noise : List Int := [-3,-3,-3,-3,3,3,3,3,3,-3]
def common : List Int := [-15,5,-7,-3,-5,-1,3,7,-21,-27]

theorem ruleA : run 1 (-32) 20 (-8) 8 pulses noise = common := by decide +kernel
theorem ruleB : run (-2) (-338) 146 (-74) 26 pulses (noise.map (fun x => -x)) = common := by
  decide +kernel

end DeepThought.PhaseTen
