# Perfect temporal orientation from a single collective constraint

Take the [reversible transfer](ORDER_TRANSFER.md) with k positive source
bits and k+1 frame blocks. The reader sees the circular reply indicators
in one of two directions, with adjacency intact and no origin marker.
The reader knows the source law. Require both of the following.

1. Deleting any one **source bit** leaves the uniform distribution on all
   remaining bits. This implies the same for every proper subset.
2. Every possible **record** identifies which way it was presented.

For this protocol both conditions hold **if and only if k is even and the
source is uniform on words with an odd number of zeros**. The parity choice
excludes the all-ones message. That message produces a train of equally
spaced pulses whose direction is ambiguous.

For example, choose 99 independent fair bits and set the 100th so that
the total number of zeros is odd. Any 99 of the 100 bits have exactly the
independent fair law. The 303-step reply ring identifies the direction
without error. The constraint removes one bit of source entropy. This is
an ensemble statement, with no promise that a subset of the recorded pulses
is uninformative. The message itself may remain ambiguous up to rotations.

## Why the source is forced

Represent the law by its density P relative to the uniform distribution.
Every deletion leaves two completions, so their densities must sum to two.
The all-ones message has density zero by the direction requirement. Each
single flip then alternates the density between zero and two. The
[parity rigidity theorem](ParityRigidity.lean) makes this argument exact.

The frame prepends a one. Its zero count is unchanged. On mixed frames,
[reading backwards](TIME_DIRECTION.md) swaps the counts of zeros and ones.
When k is even their sum is odd, so exactly one reading passes the parity
test. This selects one orientation from every mixed reversal pair. The
constant ring is unusable. When k is odd the two counts have the same
parity. Every supported message has a supported backward interpretation.

## What this means for the preparation result

The [weak directional bias](DIRECTION_ODDS.md) of independent fair bits
decays as the records grow. A single global constraint keeps orientation
perfect at every positive even source length while preserving all proper
source marginals. This identifies which assumption mattered in that limit.
The observer still relies on a shared preparation rule and a discrete
cyclic order. No thermal selection or fundamental arrow of time is derived.

[Lean](HiddenDirection.lean) proves the classification in `dichotomy`,
the equality of all statistics insensitive to one bit in `invisible`, and
the reversal-pair criterion in `complete`. Run `atlas/check-hidden-direction.sh`
and `python3 -B atlas/test_hidden_direction.py`. The latter exhausts lengths
1 through 11 using the reply traces themselves.
