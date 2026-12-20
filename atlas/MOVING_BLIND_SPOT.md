# A moving blind spot in a smooth reversible system

Take 100 oscillatory modes, including a constant mode. At every integer
tick record 99 of 100 sites. Move the missing site one step backwards
around the ring each tick. Every site is observed infinitely often.

**Exactly one complex degree of freedom remains hidden forever.**
One additional exact complex reading at any site at any noninteger
time resolves it. Even the 99 readings at tick zero plus that extra
reading suffice.

[MovingBlindSpot.lean](MovingBlindSpot.lean) proves this for every
n ≥ 2. The earlier [frame model](FRAME_LAW.md) allowed a new hidden
bit at each tick. Here the entire trajectory is fixed by n complex
amplitudes at the start. Time is an external parameter.

## What the sensors see

For k and j from 0 to n−1 let the initial amplitudes be xₖ. The flow
multiplies xₖ by exp(2πikt/n). A site combines all the modes via

    Yⱼ(t) = Σₖ xₖ exp(2πik(t+j)/n).

The amplitudes evolve independently. The site coordinates mix them
through an invertible Fourier transform. This is a linear model of
coherent propagation. It assumes neither nonlinear entrainment nor
a particular physical coupling.

At integer ticks Yⱼ(t) equals Y at site (j+t) mod n at time zero.
Omitting j = −t mod n therefore skips the same initial value every
time. At tick zero the missing direction in amplitude space consists
exactly of offsets xₖ ↦ xₖ+c shared by all modes. Theorems `initial`
and `hidden` give the two directions. The hidden contribution is

    c (1 + z + … + zⁿ⁻¹),    z = exp(2πi(t+j)/n).

This vanishes at every observed integer position. It cannot vanish
between ticks for nonzero c because zⁿ ≠ 1. This proves `recover`.
The decisive feature is synchrony between sampling and propagation.
Keeping the omitted site fixed instead lets two consecutive ticks
cover the whole initial ring, since n ≥ 2.

## Exact recovery can be fragile

Normalise readings by dividing by n. For odd n at the half-tick, the
site j = (n−1)/2 sees c/n because the summands alternate. Lean proves
this in `opposite`. At site 0 the geometric sum instead gives magnitude

    |c| / (n sin(π/(2n))) > 2|c|/π.

The inequality uses sin u < u for u > 0 and is a paper calculation.
At n = 101, the same hidden signal produces over 64 times the response
at site 0. With the integer data held exact, an additive error of radius
ε at the opposite site maps to radius nε in c. The exact theorem makes
no robustness guarantee for noisy data or magnitude-only sensors.

Run `sh atlas/check-moving-blind-spot.sh` for the Lean axiom audit and
`sh atlas/check-tests.sh -p 'test_moving_blind_spot.py'` for numerical
controls. This is a Fourier sampling construction. No claim of
literature priority or evidence for a specific physical substrate follows.
