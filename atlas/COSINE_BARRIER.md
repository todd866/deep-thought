# One continuous final reading leaves almost every phase reversible

Suppose we record all n cosines of n independent phases. Allow any one
additional continuous real-valued measurement of the entire configuration,
including nonlinear interactions and dependence on the first readings.

**There exist two configurations with identical complete records and at
least n−1 phases exactly a half-turn apart.** This is sharp. Recording
the sine of phase one as the last reading protects that phase completely.

For 1,024 phases that means 1,023 simultaneous reversals can be hidden
even with perfect resolution. The squared chord distance is at least
4(n−1). The pair can depend on the chosen measurement.

## The path that forces a collision

Start every phase at +i. Rotate them one at a time along the right
semicircle to −i. The second configuration follows the complex conjugate
of the first. Every cosine agrees throughout. All phases except possibly
the one in motion are opposite between the two configurations.

At the end, the two configurations have exchanged places. The difference
between their final readings is continuous and changes sign, so it must
vanish somewhere. This proof works for a scalar readout with arbitrary
continuous dependence on all the phases.

## Where exact feedback pays

The [adaptive construction](PHASE_FEEDBACK.md) recovers all phases
using the cosines and one tailored linear reading. Lean now proves
its final reading as a function of the original phases is necessarily
discontinuous for n ≥ 2. The obstruction applies to every continuous
replacement for that final scalar.

The [balanced tree](BALANCED_TORUS.md) also uses n+1 coordinates.
It can remain continuous and injective because it changes the whole
record. Fixing the first n coordinates to cosines is a substantive
constraint. This result is about possible pairs of states, not an
observed physical reversal over time.

[Lean](CosineBarrier.lean) · [Numerical path checks](test_cosine_barrier.py).
Run `sh atlas/check-cosine-barrier.sh` and
`sh atlas/check-tests.sh -p test_cosine_barrier.py`.
