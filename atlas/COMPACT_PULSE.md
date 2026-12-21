# Can a reversible pulse hide a signal forever?

[Lean proof](CompactPulse.lean) · [Finite predecessor](PulseMemory.lean)

Fix two initial states and a detector. A test applies the same finite list
of pulses to both states and compares the detector readings. The empty
list is allowed. Call a pair detectable at threshold δ if some test
separates the readings by strictly more than δ.

With a compact metric state space, distance-preserving pulses and a
continuous detector, every intervening pulse sequence preserves
detectability at every threshold (margin, recover). For example, take
a finite collection of phases on circles, with each pulse adding a fixed
vector of angles. The result allows different pulse orders and does not
require the controller to have an undo command.

Why it works. Pairs that pass every test with separation at most δ
form a closed set. Applying a common pulse sequence keeps them in
that set, since we could prepend the sequence to any test. Repeating
that sequence brings the pair arbitrarily close to its starting point.
Indeed, compactness gives two close iterates, and distance preservation
lets us cancel their common prefix. Closedness now rules out entering
the set permanently from outside.

The detecting test can depend on the pair. There is no claim about
a deadline, exact restoration, or one decoder for every unknown state.

## A reversible counterexample

Put a bit at each integer and observe position zero. Move the tape one
place left per pulse. Compare an all-zero tape with one carrying a single
one at zero. The detector distinguishes them immediately. After a pulse,
the one sits at −1. Every allowed future test sees only zeros.

The product space is compact, and the shift and its inverse are continuous
(tapeLoss). The inverse exists but is absent from the allowed controls.
The shift cannot preserve distances in any compatible compact metric,
by the preceding result with a discrete detector. Adding a reverse pulse
would restore access. The lost distinction survives in the tape.

Run atlas/check-compact-pulse.sh for the hosted Lean and axiom checks.
