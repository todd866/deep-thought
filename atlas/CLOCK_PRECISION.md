# An entire product of circles behind one record

For every positive sensor tolerance, there are smooth reversible
four-mode systems whose phase is uniquely readable with exact sensors
but completely unresolved by one admissible record. The clock modes
can be unequal throughout. Any number of independent copies can share
this ambiguity, including countably many.

## A sharp threshold

Use the [relative clock](RELATIVE_CLOCK.md), measuring unnormalised
complex Fourier site values. Choose 0 < d < 1. For |z| = 1 set

    x(z) = (z−1, (1−d)z, (1+d)z, z+1).

Modes 1 and 2 start aligned. Their amplitudes differ by 2d. The rate
is 7 + 2d² for every phase, so even exact timestamps agree. At tick m,
site j is retained when q = exp(2πi(m+j)/4) differs from 1. Its reading is

    q³ − 1 + d z (q² − q).

At tick 0, site 2 gives −2 + 2dz, which determines z within this family.
The gain |q² − q| is at most 2, attained there. Thus for two phases z,w
one record can fit both within complex error radius ε per reading exactly
when d|z−w| ≤ ε. The midpoint record works. Opposite phases require ε ≥ 2d.

At that same threshold, the single record q³ − 1 fits **all phases**
at every retained site and tick. For example d = 0.001 needs error
radius 0.002. Two opposite phases still differ by 2 in mode zero.
The phase dependence has become small in the readings alone.

## What Lean checks

[ClockPrecision.lean](ClockPrecision.lean) proves the response, exact
recovery, pair and whole-circle thresholds. The homeomorphism
`coordinates` uses the continuous inverse z = x₀ + 1. The theorem
`hiddenProduct` places a copy of the product of unit circles, with its
product topology, inside the states compatible with one record. Each
ring has the same rate and the same per-reading tolerance. This is
a subset of the compatible states, with no claim to exhaust them.

The infinite extension uses independent copies. There is no finite
total energy bound over infinitely many rings, no shared Euclidean
error budget and no claim of uniform robustness as d tends to zero.
For fixed d, reducing ε below 2d rules out a common record for the
entire circle. The construction assumes bounded errors that can vary
with event and sensor. It says nothing about typical random noise.

A control matters here. With any unknown **constant additive bias** at
site 1, subtract its first two readings. The bias cancels, and the
coefficients of z differ. The theorem `fixedBias` proves exact recovery
within this family for that error model.

Run `sh atlas/check-clock-precision.sh` and
`sh atlas/check-tests.sh -p test_clock_precision.py`.
