# When computation has no unique chronology

The [single-history test](UNORDERED_CLOCK.md) rejects the square
00, 01, 10, 11. With a different interpretation it is a complete
description of two independent writes. Here the input is a **catalogue
of possible configurations**, without timestamps or a designated blank.
It need not be the observed history of a single run.

Each named coordinate records one event. A finite partial order specifies
prerequisites. A configuration is any set containing the prerequisites
of every event it contains (an order ideal). Each bit has an unknown
blank polarity. Assume the catalogue contains exactly all ideals, with
these fixed bit flips. There are no extra mutual exclusions.

## How many directions are missing?

Join two coordinates when only three of their four bit pairs occur.
Let c count connected components, including isolated vertices.

**There are exactly 2^c possible blank vectors.** Choosing one polarity
in each component recovers the rest, and hence the whole prerequisite
order. Reversing one component dualises its order independently. An
isolated event has two polarities but the same abstract order in either.

Indeed, comparable events exhibit exactly three pairs. The missing pair
would complete a dependent event without its prerequisite. Incomparable
events exhibit all four, as witnessed by the empty and full sets and
the two principal ideals. If the forbidden raw pair is (x,y), the blank
bits u,v must satisfy u XOR v = 1 XOR x XOR y. Thus the difference
between any two valid blanks is constant on every connected component.
Conversely, complementing every ideal within a component gives exactly
the ideals of its dual. Components have no cross constraints, so all
those flips are possible independently. With unrestricted binary side
information the worst-case cost of specifying the blank is exactly c bits.

The [checker](concurrent_clock.py) also handles invalid inputs. Reject
pairs showing fewer than three patterns and inconsistent polarity
cycles. For one propagated blank, take i before j when every row
containing j also contains i. Implication is transitive and distinct
events cannot imply each other under the pair test. Verify the empty
and full sets and every legal one-event extension of every row. Any
missing ideal would have a first missing prefix in a prerequisite-respecting
listing. A failure cannot be repaired by another propagated blank, since
any genuine solution would make all component flips valid. The pair
test alone accepts the cube missing 111, which fails this final check.

## What survives without a scheduler?

Fix a blank and assign each event a reversible operation on a common
register. Every legal schedule executes each event once after all its
prerequisites. Equality means agreement on every initial register value.

**All legal schedules implement the same program exactly when every
incomparable pair commutes.**

To compare two schedules, bring the first event of the target schedule
forward through the other one. Every crossed event is incomparable
with it. Repeat on the suffix. Conversely, for an incomparable pair take
the union of their strict predecessor sets as a common prefix. Both
orders of the pair are now available with the same remaining suffix.
Cancellation of the reversible prefix and suffix forces commutation.

For example, take a three-valued register. A swaps 0 and 1 and B swaps
1 and 2. From 0, AB ends at 2 and BA at 1. The write record ends at
11 either way. A single extra order bit resolves this ambiguity. If A
and B act on separate registers the same square permits both schedules
with an identical result. The catalogue alone cannot tell which
operations were assigned.

## Can the result survive even an unknown blank?

Make one additional convention. Traversing a write backwards applies
the inverse operation. Suppose the commutation test passes. Group
events by connected component, which is allowed since components
commute. Write Gᵢ for each component program. Flipping a component
reverses the schedule and inverts every step, yielding Gᵢ⁻¹.

**The final program is independent of every admissible orientation
exactly when every Gᵢ squares to the identity.** Sufficiency follows
factor by factor. Necessity follows by flipping just one component and
cancelling the unchanged factors. Individual steps need not square to
the identity. Two successive inverse rotations give a simple example.

These conclusions distinguish local precedence, global chronology and
a reproducible computation. They assume event identities, complete
possibilities and a rule for the operations. They supply no duration
or physical mechanism for producing the catalogue.

## Verification

[Lean](ConcurrentClock.lean) verifies the two-bit constraint, propagation,
reversible cancellation, invariance along chains of exchanges, reversal
of a program and the single-component criterion. The catalogue proof
and connectivity of legal schedules are on paper. [Audit](check-concurrent-clock.sh).
[Tests](test_concurrent_clock.py) compare every nonempty catalogue through
three named bits with exhaustive partial-order and blank enumeration,
and check finite permutation examples for schedules and component flips.

[Record winding](RECORD_WINDING.md) exhibits global path dependence when the catalogue has holes.
