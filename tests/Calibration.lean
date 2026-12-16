import Suspension
open Worlds DeepThought.Calibration

namespace CalibrationTests

-- The first two observations determine the third difference, yet neither
-- endpoint has a unique mark until a reference is supplied.
def readings : List Law := [([0, 1], true), ([1, 2], false)]

example : TargetIdentifiable readings [2, 0] :=
  combine_target_identifiable readings [true, true] _ true rfl

example : ¬ Nonempty (World (readings ++ [([2, 0], false)])) :=
  wrong_implied_world readings [true, true] _ true rfl

def starting : State := fun i => i == 0

example : ¬ TargetIdentifiable readings [0] := by
  intro same
  have bad := same starting (fun i => !(starting i)) rfl rfl
  exact Bool.noConfusion bad

example : TargetIdentifiable (readings ++ [([0], true)]) [2] :=
  combine_target_identifiable _ [true, true, true] _ false rfl

open DeepThought.Suspension

-- Adding as many suspension directions as desired preserves the obstruction.
example (poles : List Bool) :
    ¬ ((incidence readings [2, 0]).iterate poles).possible false := by
  rw [measured_world]
  exact wrong_implied_world readings [true, true] _ true rfl

example (poles : List Bool) (b : Bool) :
    ((incidence readings [0]).iterate poles).possible b := by
  rw [measured_world]
  cases b
  · exact ⟨⟨fun i => !(starting i), rfl⟩⟩
  · exact ⟨⟨starting, rfl⟩⟩

end CalibrationTests
