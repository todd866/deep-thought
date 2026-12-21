# Where primes enter a reversible clock

Consider two reversible reflections of a cyclic phase i. The first sends
i to a−i and the second sends j to a+1−j. Together they advance the
phase by one. This works for any cycle length. Neither reflection
discards information. A readout that identifies phases can do so.

## What counts as a smaller clock?

An N-phase cycle refines an m-phase cycle if the latter can be read from
the former at every step. Suppose an intermediate record is determined
by the fine phase, determines the coarse phase, and can update itself
from its current value alone. Its labels can be arbitrary. Its equality
classes must be congruence classes modulo some d with m dividing d
and d dividing N. This follows by taking the first return of its initial
value. Equality propagates forward, and the fine cycle lets us move
any equality back to the start by advancing to a multiple of N.

So for N = mp and p ≥ 2 the refinement has no strict intermediate
clock exactly when p is prime. For example, 3 to 12 factors through 6.
The step from 3 to 15 cannot be split. A binary sensor that reports
only whether the phase is zero need not predict its next reading.
The restriction to autonomous records matters.

## What is gained and lost?

Two phases of periods a and b admit ab pairs. A common step of one on
each visits lcm(a,b) pairs before returning, by the simultaneous
congruence test. There are gcd(a,b) such orbits. Fixing one relative
alignment selects an orbit. For 4 and 6 there are two orbits of length
12. Their invariant is whether the phase difference is even or odd.
A single orbit supports a longer clock than either component.

A new prime period p multiplies the existing period by p exactly when
it does not already divide it. A higher power of an existing prime can
also increase the period. These are counts of distinguishable phases,
with no inference about manifold dimension or thermodynamic cost.

## Direction and hidden cycles

For an orbit of prescribed length N and a command invariant under the
first reflection, one N-cycle suffices if its word has a reflection
axis. Otherwise the reflected cycle must be disjoint, requiring 2N
states. A pair of oppositely travelling cycles attains that bound.
Repeating a word any number of times preserves existence of an axis.
Thus a hidden cycle of k laps costs km states for a reflection-symmetric
m-letter word and 2km otherwise, when the required orbit length is km.

[Lean](PrimeFolds.lean) and [tests](test_prime_folds.py). Run
`atlas/check-prime-folds.sh` and `python3 -B -m unittest atlas.test_prime_folds`.
The mathematics assumes distinguishable phases and an ordered operation.
It leaves open how an initially undifferentiated system would generate
a first distinction, select an offset, or produce a physical clock.
