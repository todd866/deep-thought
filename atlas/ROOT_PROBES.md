# When unlimited rotations buy no worst-case resolution

In a complete [balanced tree](BALANCED_TORUS.md) with k = 2ᴰ − 1 phases,
compare configurations at least 2 apart in Euclidean chord distance.
An observer chooses any rotation of each phase and receives the vector
of all leaf coordinates with Euclidean error at most ε per round.
The same probe acts on both candidate configurations. The observer can
use arbitrary memory, including the full sequence of previous reports.

**The exact worst-case threshold is ε = 1/(k+1).**

* Below it, one report suffices to distinguish any specified pair at
  least 2 apart, whatever common rotation preceded the reading.
* At or above it, two opposite root states can produce identical reports
  forever under any deterministic adaptive rotation policy.

For 1,023 phases that is an error radius of 1/1,024 for the entire
measurement vector. This is an absolute distance in this normalisation,
not an error allowance on every coordinate separately.

## Why the root is different

When only the incoming scalar changes, a node sends half the difference
along its phase direction. The two squared output differences therefore
sum to one quarter of the squared incoming difference. Every remaining
level repeats this reduction, regardless of the intervening phases.

Opposite roots with matching descendants consequently have encoded
distance 2/2ᴰ under every common rotation. Their midpoint lies within
1/2ᴰ of both. Respond with that midpoint at each round. Both histories
agree, so the observer chooses the same next probe in both worlds.
Lean constructs this infinite transcript explicitly. Conversely a common
report requires encoded distance at most 2ε. The balanced tree's lower
distance bound gives the one-report guarantee.

The [largest gain](PHASE_GAIN.md) on a different pair is k. The same
geometry can make a deep difference highly sensitive to context while
the root separation is independent of context.

The errors here may depend on the states and probes. The theorem leaves
open averaging under independent noise and interventions that mix phase
coordinates or measure internal nodes directly.

[Lean proofs](RootProbes.lean) · [Rational checks](test_root_probes.py).
Run `sh atlas/check-root-probes.sh` and
`sh atlas/check-tests.sh -p test_root_probes.py`.
