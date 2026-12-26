# How much history is hidden behind a uniform queue?

In the [history-dependent tag model](HISTORY_TAG.md), the controller
must display each binary write and support arbitrary subsequent deletions.
Every reply echoes the removed value plus one bit that can depend on the
internal state. Each fixed command is reversible. The environment supplies
legal operations. We count controller states compatible with one specified
pending queue, across all legal histories from the prepared start.

For capacity d ≥ 2 and n pending zeros, the exact minimum is

| Queue | Required states for this queue |
|---|---:|
| Empty | 1 |
| 1 ≤ n < d | 2^(n−1) |
| n = d | 2^(d−2) |

The same controller attains these bounds simultaneously. Its total
register has d bits. For 40 zeros with even one spare position this
forces **549,755,813,888** possible states. This covers arbitrary
interleavings. It does not raise the lower bound for the narrower
experiment consisting of a single burst and a drain.

## Why every additional zero can double the count

Let H(n) count states for n zeros. Form a set A(n) by taking every
state behind i zeros, writing a one and then writing n−i more zeros,
for all i from 0 through n. This requires n < d.

These contributions are disjoint. At the first step backwards where
histories diverge, one display says one and the other says zero.
The preceding common writes can be inverted. Hence

    |A(n)| = H(0) + … + H(n).

Delete the sole one. The controller lands behind n zeros. Its resulting
state and the one-bit tag recover the predecessor, so |A(n)| ≤ 2 H(n).
Thus H(n) dominates the sum of the previous counts. Starting with at
least one empty state gives H(n) ≥ 2^(n−1) for positive n below capacity.
At capacity one more zero can be written from depth d−1, preserving
all distinctions by injectivity.

## One collective relation suffices

Use a padded binary stack whose active length equals the queue length.
Keep the stack parity equal to the parity of the actual pending messages.
On a write push the input. When a deletion echoes a, send the stack top t
as tag, undo that top write and toggle the new top by a XOR t. If the stack
becomes empty then a = t, so the correction vanishes. Each fixed command
extends to a permutation. No length input is needed.

Knowing a nonempty queue fixes the parity of its active stack, leaving
at most n−1 free bits. A full queue also fixes the stack top, because its
last operation was a write. This gives the matching upper bounds. The
construction bounds ambiguity for every queue of that length. The lower
bound above uses the all-zero queue specifically.

These are worst-case counts, with no probabilities or heat assigned.
[Lean proofs](HiddenQueue.lean) use the device invariant from HistoryTag.
Reachable sets are themselves such an invariant, so the lower bound
does not require counting unreachable states. Run
`atlas/check-hidden-queue.sh` and `python3 atlas/test_hidden_queue.py`.
