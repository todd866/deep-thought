# How much can two more readings reveal?

Record the cosine of each of n independent phases, then take any two
continuous real readings of the full configuration. For n ≥ 3, some
distinct pair of configurations gives exactly the same record while at
least n−2 phases differ by a half-turn. Recording the first two sines
protects those two phases, so this worst-case count is sharp.

The pair depends on the readings. This says nothing about how often
collisions occur under a distribution. For n = 2 the bound is zero and
the two sines recover everything.

## Why two readings need a disk

The [one-reading proof](COSINE_BARRIER.md) uses a path. Two scalar
differences might vanish at different points along it. Instead we build
a disk of pairs with matching cosines and take the complex difference
of their two readings. Opposite boundary points exchange the pair.
A nowhere-zero difference would normalise to a circle map with a
continuous real angle over the disk. On its boundary that angle agrees
somewhere at antipodal points, contradicting the exchange of signs.

The counting step uses a unit direction (x,y). Clip each value
4(n+1)(x+i y) to [−1,1] for indices i from 0 to n−1. At most one value
can be strictly inside that interval. Two such indices would force
both |x| and |y| below 1/2. Moving out from the centre, replace constant
scores of 1 by the clipped scores one coordinate at a time. At most one
more coordinate is in transition. Multiply each score by π/2 and take
the two opposite signed angles. Every saturated score gives a half-turn.

This is a low-dimensional Borsuk–Ulam argument applied to a specific
observation model. Priority for the sharp formulation is unestablished.
The formal proof uses circle lifting and the scalar antipodal theorem.

Run `sh atlas/check-two-cosine.sh` for the Lean and axiom checks and
`sh atlas/check-tests.sh -p test_two_cosine.py` for the numerical checks.
