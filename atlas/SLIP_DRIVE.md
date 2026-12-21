# Two simultaneous sources suffice, and one cannot

Consider the two opposite staggered plans on a ring of 2n sites, n ≥ 2,
0 ≤ a < 3b. Require continuous displacement plans and drag at most
B = n(5a/9 + b). Read out h, the vector of absolute circular errors.
For a symmetric nonnegative zero-diagonal row-stochastic matrix P and
positive pinning μ, count the nonzero entries of the equilibrium load

    f = (1 + μ)h − Ph.

Minimise the peak count along the path. **The answer is two**, even
requiring nonnegative loads. Source locations may change.

* Lower bound. [SlipHandoff.impossible](SlipHandoff.lean) forces a
  snapshot incompatible with even one freely chosen exceptional site,
  allowing P and μ to vary. Two sites share a positive maximum, so each
  needs a positive load since Ph there cannot exceed that maximum.
* Upper bound. [SlipDrive.switch_two](SlipDrive.lean) uses μ = 1 and
  P uniform off the diagonal throughout. This readout network is dense.
  The drag functional still uses the original ring neighbours.

## Why the extra deviations help

At every single-site change of the [frontier](SLIP_GATE.md) take the
midpoint of the two plans. Contract toward the uniform plan −1/6 by
a fraction 1/(2n). The midpoint costs at most B + b/4. The uniform
plan costs B − n(a+b)/2. Convexity therefore keeps the contracted
point within B. The changing site stays at half a turn of error.
Each other site carries δ = 1/(4n). The load is exactly 1−δ at the
changing site and zero elsewhere.

Consecutive contracted points share a binary cell. On the connecting
segment the absolute errors interpolate linearly within that cell, so
the load transfers continuously between two sites. The first and last
segments ramp from and to zero. Convexity bounds summed squared error
throughout by 1/4 + (2n−1)/(16n²). This is a construction bound.

## What the theorem leaves open

The path parameter orders plans. No equation of motion selects the
path. The externally scheduled load accounts for the absolute readout,
which loses the signed branch information. The theorem does not give
two fixed actuators, autonomous switching, hysteresis or reversibility.
A dynamical test must specify a state update and predict the handoff
from initial conditions without supplying its site sequence.

Run atlas/check-slip-drive.sh and atlas/check-slip-handoff.sh for the
two directions. The independent rational samples in test_slip_drive.py
recover the loads from the displacements, including half-turn ties.
