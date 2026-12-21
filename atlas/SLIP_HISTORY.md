# Long causal histories with few registrations

The [signal bound](SLIP_SIGNAL.md) used synchronous rounds. Here there
is no common update index. Events have local dependencies on an even
ring, with no infinite chain backwards. Different parts of the ring can
advance independently. The ordering of causes is a premise.

Compare two evaluations of the same event graph. Only a designated root
can change without a changed input. Each event reads parents at its own
site or either neighbour. Output events are chosen at each site and read
locally. The reference outputs are nonnegative with sum L. Event values
can contain arbitrary internal memory.

## Result

Take 2n sites, n ≥ 2, and 0 ≤ 3a < b. Let c = (b−3a)/(48b) and L < c.
For every continuous switch at baseline drag and peak summed squared
error at most 1/4 + ε, there is a half-turn snapshot with this property.

Every such event network reproducing its absolute circular deviations
has a path of d changed dependencies from the root to an output with

    (c − L)² ≤ 2d ε.

Each dependency joins two events that differ from their respective
reference values. This does not imply that one parent by itself was
necessary for the child's change.

Now attach any nondecreasing natural-number registration count to the
events. Write R for the difference between the selected output and root
counts. There is a chain of the same length to that output containing
k consecutive dependencies with constant count, where

    d + 1 ≤ (R + 1)(k + 1).

In particular the combined inequality verified in registration is

    (c − L)² + 2ε ≤ 2(R + 1)(k + 1) ε.

For d=100 and R=3 at least 25 consecutive dependencies are silent.
The count can be constant everywhere. It can also increase on every
dependency if the event order permits such a labelling. The theorem
does not force a specific clock or provide the mechanism for a write.
Silence refers to that count along the chain, not every observable.

## Proof and limits

Well-founded induction traces each changed output to the root. Select
a longest of those finitely many witness chains. All changed outputs
lie within that many hops of the root, so the earlier spatial bound
applies. The proof reuses the snapshot criterion to turn this geometric
fact into a depth inequality. No synchronous implementation is required
of the original network. A separate counting induction splits a chain
into runs of equal registration count.

This distinguishes causal order from registered time. The input
deformation is already a continuous path. The network describes one
snapshot, and is not required to generate that entire path. Elapsed
physical time enters only if a positive per-edge latency is supplied,
as in elapsed. Neither spontaneous dynamics nor the origin of causal
order follows from the result.

Run atlas/check-slip-history.sh for the Lean audit. The independent
atlas/test_slip_history.py covers all 720 single-sweep orders on a
six-site example, all 29,524 increment sequences over {0,1,2} up to
length nine, and a sharp 100-edge example.
