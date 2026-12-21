# When anonymous observations force a binary code

For six channels, take 32 paths in each of two populations. Let each
phase go once around a unit circle, clockwise or anticlockwise. Put all
paths with an even number of clockwise phases in one population and
all paths with an odd number in the other.

Omit any one phase and both populations show the same 32 five-channel
histories, including their timing. Flipping the omitted direction pairs
the populations. A different omission can require a different pairing.
Persistent identifiers linking observations across omissions could
therefore reveal the difference.

## Minimum and equality

For any positive d, suppose two finite populations have identical
multisets after deleting each single channel, yet their full joint
multisets differ. A channel can be an entire trajectory or any other
value. Each population needs at least 2^(d−1) members.

Pick a record with different counts. Mark the channels where each
member differs from that reference. Deleting a channel adds together
the counts for two masks differing only at that channel. Since these
sums agree across populations, the count differences change sign
across every edge of the Boolean cube. Starting from the empty mask,
all 2^d differences must be nonzero.

At equality, each mask occurs once across the two populations.
Matching after omission must pair adjacent masks since the same mask
cannot occur twice. Along each such edge only the omitted channel
can change. Consequently every channel has one fixed alternative to
its reference value, and population membership alternates by parity.
Lean proves this classification in `cube`. It concerns the observed
records, without specifying how the population formed.

## The oscillator example

At a quarter turn, every pair from opposite populations differs by
half a turn in at least one channel. Thus a single simultaneous reading
of all channels separates the populations even with errors strictly
below a quarter turn per channel. Under independent continuous
endpoint-preserving retimings of the two paths, an antipodal encounter
still occurs, though its timing can change.

[Lean proof](PathPop.lean) · [Verification script](check-path-pop.sh)
