# How much history does one winding number miss?

Use the [three-bank record](RECORD_WINDING.md) with k named bits per
bank. Its parity projection is a six-cycle. Consider only monotone
histories from empty to full taking every projected step clockwise.

**Exactly (k!)³ such histories have the same endpoint and the same
projected trajectory. A reversible register of exactly (k!)³ states can
distinguish them while agreeing on every filled square.** This separates
the histories even if deformations are allowed to undo writes.

| Bits | Independent loops in the full graph with squares filled | Histories at maximum winding |
|---:|---:|---:|
| 3 | 1 | 1 |
| 6 | 25 | 8 |
| 9 | 289 | 216 |
| 12 | 2,689 | 13,824 |
| 15 | 23,041 | 1,728,000 |

The middle column is the rank of the free fundamental group. The
last counts a particular family of directed paths, not generators of
that group. Distinguishing the 15-bit family needs 21 bits of auxiliary
storage. The construction charges persistent states and assumes the
edge rule can inspect the current snapshot and identity of the bit written.

## Geometry before projection

Fix the exact bits in two banks and let the third bank vary. Whenever
both parities of that bank are legal, this gives a full k-cube. Every
edge belongs to exactly one such cube. Every legal square varies just
one bank, since two different banks would project to a full square
in the six-cycle. Each allowed vertex belongs to two cubes, one for
each available bank. Two distinct cubes meet in at most one vertex.

Fill the higher faces of these cubes as well. Cells of dimension three
and above do not change the fundamental group. Each full cube can now
be replaced, relative to its corners, by the star joining its centre to
all corners. For instance, triangulate the boundary, map its original
corners to themselves and extend over its faces in the contractible
star. Extend over the interior the same way. The composite back in the
cube is homotopic to the identity by straight lines fixing the corners.
On the star interpolate along the unique tree paths. These replacements
agree at shared corners. Suppressing the degree-two corner vertices
leaves a graph with one node per cube and one edge per allowed snapshot.

Put q = 2^(k−1), the number of bank words of each parity. The six
projected edges give 6q² cubes and the six vertices give 6q³ snapshots.
The graph is connected by the reversible detours in the earlier note.
Contracting a spanning tree leaves 1 + 6q²(q−1) independent loops.

## A register that separates the paths

The clockwise bank sequence is ABC repeated k times. Assigning the
named bits to these slots takes one permutation per bank. There are
(k!)³ choices, forcing that many register states at the common endpoint
if all choices must be recoverable. Start three permutation registers
at the sorted lists. Each records the bank's write order so far followed
by its unused labels in increasing order.

For each cube choose vertex permutations P of the register states.
On an edge from x to y first apply the inverse of P(x), then P(y),
using the potentials of that edge's cube. The intermediate factors
cancel on any path inside the cube. Thus every edge is reversible and
all legal squares commute. A vertex shared by two cubes may have
different potentials in those cubes. That freedom stores the history.

Here is the explicit choice. In an A cube let j count written B bits.
In a B cube count written C bits. In a C cube take the number of written
A bits minus one. These counts are constant within the respective cubes.
Ignore invalid j outside 0 through k−1 by using identity potentials.
At the next clockwise write the active bank has j bits set.

Use identity except at vertices whose active bank has j+1 bits set,
forming a set T. For each ordered prefix of j distinct labels from T,
let z be the unique member of T missing from that prefix. Exchange
the following two register lists, keeping the other banks unchanged.

* The prefix followed by all remaining labels in sorted order.
* The same prefix followed by z and then the unused labels in sorted order.

Coincident lists are fixed. Different prefixes give disjoint exchanges.
The potential is an involution. At the source of a clockwise write it
is the identity. At the destination the exchange appends precisely the
label just written. Induction yields the three requested permutations.
This proves attainability. Since backtracking and square exchanges
preserve the register, the distinguished paths are also inequivalent
under these deformations.

The six-cycle projection keeps the same signed displacement 3k for
all these histories. The full configurations differ along the way.
A reader restricted to parity alone could never implement this register.
The example establishes capacity under a designed coupling, with no
claim that a physical system automatically retains all available history.

## Checks

[Lean](RecordLoopMemory.lean) checks potential cancellation, inversion, square
agreement, extension of a partial injection, permutation counts, the
state lower bound and loop-count arithmetic. The geometric reduction
and the explicit register invariant are paper arguments.
[Audit](check-record-loop-memory.sh). [Tests](test_loop_memory.py) check the
cube incidence graph through k = 4, every clockwise programme through
k = 4, all 120 orders in each bank separately at k = 5, the potential
involutions through k = 5 and all legal squares with all register inputs
at k = 2. [Implementation](loop_memory.py).

[All monotone histories](RUN_CLASSES.md) determines the exact register size across all windings.
