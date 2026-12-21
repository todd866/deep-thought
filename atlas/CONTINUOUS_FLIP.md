# Same speed, unavoidable maximum separation

The two [145-state cycles](WINDING_FLIP.md) visit exactly the same
centres. A speed measurement cannot distinguish their continuous
interpolations, even at arbitrarily fine resolution within each step.

Interpolate consecutive six-phase centres across the 145 unit steps by shortest
coordinate arcs at constant speed within each unit step. Because every step in
both cycles has maximum wrapped displacement 53 grid units (`53 × 10/29`), both
closed loops have identical speed `530/29` in the max wrapped metric (period
`50` per coordinate).

Their six-coordinate winding vectors are `(8, 53, -18, 31, -9, 16)` for the
original cycle and `(6, 41, -14, 23, -7, 12)` for the flipped cycle.

Under any continuous retimings preserving start and end, the lifted
second-coordinate difference moves continuously from `0` to `600` (`12` turns
of `50`). By the Intermediate Value Theorem, it attains all 12 distinct
thresholds `25 + 50j` (`j = 0..11`), forcing at least 12 distinct antipodal
encounters on the second coordinate.

In the maximum wrapped metric, 25 is the diameter of the entire
six-torus. Each encounter therefore separates the full states as
far as possible. The time changes may differ between the loops.
The proof only needs continuity and the two fixed endpoints.

This is a statement about the specified piecewise linear lifts.
Velocity vectors can differ, and a record of absolute positions
would distinguish the paths. The speed claim concerns the original
unit-step parametrisations. Arbitrary retiming preserves the separation
conclusion but need not preserve equal speeds.

[Lean proof](ContinuousFlip.lean) · [Verification script](check-continuous-flip.sh)
