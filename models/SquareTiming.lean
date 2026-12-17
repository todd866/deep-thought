import Std

/-! Common integer units. True is a positive vote or flag. -/
namespace DeepThought.SquareTiming

def signed (positive : Bool) (x : Int) := if positive then x else -x

def gap (c u v : Int) (x y w z : Bool) : Int :=
  signed x c + signed w c - signed (x == z) u - signed (w == y) v

def jointSecond (x w z : Bool) := if z then w else x

theorem optimal (c u v : Int) (lo : 0 ≤ v) (order : v ≤ u) (hi : u ≤ c)
    (x y w z : Bool) :
    0 ≤ signed (jointSecond x w z) (gap c u v x y w z) := by
  cases x <;> cases y <;> cases w <;> cases z <;>
    simp [signed, jointSecond, gap] <;> omega

def votes (c u v : Int) (y z : Bool) : Int :=
  signed (jointSecond true true z) (gap c u v true y true z) +
  signed (jointSecond true false z) (gap c u v true y false z) +
  signed (jointSecond false true z) (gap c u v false y true z) +
  signed (jointSecond false false z) (gap c u v false y false z)

theorem total (c u v : Int) :
    votes c u v true true + votes c u v true false +
    votes c u v false true + votes c u v false false = 16*c + 8*u := by
  simp [votes, signed, jointSecond, gap]
  omega

theorem dualMass (c u v : Int) (lo : 0 ≤ v) (order : v ≤ u) (hi : u ≤ c) :
    0 ≤ c-u ∧ 0 ≤ c-v ∧ 0 ≤ c+v ∧ 0 ≤ u+v ∧ 0 ≤ u-v ∧
    (c-u)+(c-v)+(c-u)+(c+v)+(u+v)+(u-v) = 4*c := by
  omega

end DeepThought.SquareTiming
