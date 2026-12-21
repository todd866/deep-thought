# A half-step that no continuous path can reach

The [continuous suspension](ODD_SUSPENSION.md) and [dyadic updates](ODD_DYADIC.md)
agree at whole ticks. They disagree on which states a trajectory can visit
between ticks. Start at the zero record. Advancing the continuous flow by
half a unit takes the shared phase half a turn away from registration.
Applying the algebraic square root instead gives another registered state.

[OddPaths.lean](OddPaths.lean) shows that even allowing arbitrary continuous
paths through the enlarged space cannot reach that second state from the
first. Every open neighbourhood of it is nevertheless visited by the
ordinary flow from zero. Each finite prefix of the target record can
even be matched exactly at a suitable integer update.

## The path constraint

Lift the period-one coordinate of any path to a real angle. Undo this
angle at each instant using the flow. The remaining path consists entirely
of registered states. At any fixed depth those states take only finitely
many phase values. Continuity forces each coordinate to stay constant.
The original path therefore lies in one flow orbit, although it may
pause or retrace its steps.

Two registered states are path connected precisely when their coherent
residues differ by the same integer at every depth. For a grid of 2ᵇ
subdivisions, compare records r and s with 0 ≤ r,s < 2ᵇ. A path would
give a single integer m with s − r = 2ᵇm modulo every prefix period.
The periods grow without bound, forcing equality over the integers.
Thus r = s. The next whole tick returns to the starting path component.

This is a connected space with infinitely many path components. The
distinction is between arbitrary approximation and continuous reachability.
All claims concern the completed square-barrier model with its specified
topology. Changing the ambient space can change reachability.

Run atlas/check-odd-paths.sh to check the wave at df1ba57b8 and the two
constructions together.
