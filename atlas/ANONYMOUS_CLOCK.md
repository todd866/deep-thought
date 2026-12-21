# Can oscillators supply their own reference?

Take at least two phases on a circle. A rule reads the current phases,
returns a phase, treats every permutation alike and is continuous on the
entire product of circles. Even with all inputs equal, somewhere the
output is exactly half a turn away from them.

[AnonymousClock.lean](AnonymousClock.lean) proves more. Rotate any fixed
pattern through a turn. Relative to that rotation the output visits every
phase (fullError). The starting offsets can be arbitrary.

## Why the global domain matters

Turning just one input through a full turn winds the output an integer
number k of times. Continuity makes k independent of the starting point.
Symmetry gives the same k for every input. Turning the whole pattern
therefore winds the output nk times. Subtract the desired single turn
and the relative winding is nk − 1, a nonzero integer. The intermediate
value theorem gives every relative phase, including the antipode.

A rule restricted to synchronised states can simply return their common
phase. The impossibility concerns extending it across all configurations.
The wrapped differences in [PeerClock](SHORT_PERIODS.md) use a restricted
regime. A designated reference breaks symmetry. A stored reference adds
state. Each changes a hypothesis.

## Connection to oscillator logic

[Nine-fourths at a82a4cff](https://github.com/todd866/nine-fourths/blob/a82a4cff/lean/mathlib/Unification/OscillatorLogic.lean)
encodes bits relative to a reference. Its no_reference_no_majority rules
out a rotation-invariant threshold decoder on the encoded inputs alone.
Our theorem concerns a different output, the reference phase itself.
It requires no rotation-equivariance assumption.

A test for programmable memory would hold the hardware fixed, write two
different histories, then show that the same subsequent inputs implement
two different specified functions repeatably. Neither the topological
obstruction nor Boolean circuit completeness alone establishes that test.

Run atlas/check-anonymous-clock.sh to check the proofs and their axioms.
