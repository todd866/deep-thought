# Exact memory across all monotone histories

Use the [three-bank complex](RECORD_WINDING.md). A history writes each
of the 3k named bits once, from empty to full, staying inside the allowed
graph. A register sees the current snapshot and the chosen edge. Edge
updates are permutations, reverse edges undo them and both routes around
each filled square must agree on every register input. The register starts
at a fixed value. Count persistent states only, allowing a fixed table of
operations and access to the visible snapshot.

**The most detail such a register can retain is the ordered list of
maximal single-bank runs, recording the set of named bits in each run.**
If there are N distinct lists, exactly N register states suffice to
separate all of them simultaneously, including during the computation
at each fixed snapshot on a completable path.

| Writes | Maximum clockwise histories | All run lists N | Fixed register bits |
|---:|---:|---:|---:|
| 3 | 1 | 2 | 1 |
| 6 | 8 | 32 | 5 |
| 9 | 216 | 1,904 | 11 |
| 12 | 13,824 | 286,160 | 19 |
| 15 | 1,728,000 | 87,869,312 | 27 |
| 30 | 47,784,725,839,872,000,000 | 310,039,279,951,338,947,888,312 | 79 |

For 15 writes the two signed displacements ±15 each give 1,728,000
lists, ±9 each give 12,528,000 and ±3 each give 29,678,656.
Winding alone takes six values. This counts possible distinctions.
It does not impose a probability distribution on histories.

## Why the run list is the limit

Fixing the two other banks gives a full cube in the active bank whenever
an edge of that bank is legal. All orders inside a run therefore differ
by legal adjacent exchanges. Every square lies in one bank, as shown in
[Loop Memory](LOOP_MEMORY.md). The list is unchanged by each exchange.
The following construction rules out any further identifications even if
one allows reversible detours and square deformations.

## A single register for every cube

Discard prefixes with no completion when assigning codes. Call a cube
a bank together with the fixed settings of the other two banks.

1. At each vertex assign distinct register labels to the prefix lists
   reaching it. There are at most N. Append a fixed legal completion
   from that vertex. From the completed list one recovers the prefix
   by truncating at the known set of written bits, intersecting the
   cut run with that set if necessary.
2. Within a cube, name an entry by the prefix after stripping its
   trailing active-bank run, if present. This is the first arrival at
   the cube. At most N entries occur across the entire cube. To see
   this, any completed list visits the cube at most once in the sense
   that all vertices with those other-bank settings occur consecutively.
   Even when the arrival cuts through a run of another bank, the fixed
   settings determine exactly which bits of that run have been written.
   Thus one completed list realises at most one entry. Each productive
   entry has some completion. Assign distinct labels to these entries.
3. At one fixed vertex in the cube the entry determines the prefix.
   The remaining active-bank bits written since entry are the set
   difference visible at this vertex. Thus sending a prefix label to
   its cube entry label is a partial injection. Extend it to a permutation
   P of the same N labels by pairing unused inputs with unused outputs.
   Each cube can use a different permutation at a shared vertex.
4. For an edge x to y in the cube, apply P at x and then the inverse
   of P at y. The entry is unchanged across a forward edge. The update
   therefore gives the correct new prefix code. For arbitrary inputs
   the factors cancel along any path inside the cube. This proves
   reversibility and square agreement, including on unused states.
   At unused incidences take identity permutations.

At the common terminal vertex every list has a different label. The
pigeonhole lower bound is attained. This is an existence result for
persistent storage. The tables themselves can be very large.

## Counting without building the table

Keep three remaining bit counts and the last bank. The counts determine
the current parity vertex. Choose a different bank with legal first step,
then a nonempty subset of its remaining bits. A run of length t from n
remaining bits has choose(n,t) choices. Subtract t, remember this bank
and recurse. A run of even length contributes zero signed displacement.
An odd run contributes its first step's sign. The empty remainder gives
one completion. Every list has a unique first run, so these cases are
disjoint. The recurrence uses O(k³) count states for totals alone.

[Lean](RunClasses.lean) verifies extension of the local labels, the
simultaneous construction given the two injectivity conditions, reverse
moves and cancellation. The run arguments establishing the conditions
and the counting recurrence are on paper. [Audit](check-run-classes.sh).
[Code](run_classes.py) computes exact counts and constructs the small
registers explicitly. [Tests](test_run_classes.py) enumerate every
complete history through k = 3, test all squares and reverse moves on
all labels for k = 2, and check symmetry and extremal counts through
k = 10. The larger table rows use the recurrence.

[Balanced sampling](BALANCED_RUNS.md) compares the entropy actually retained by two local direction rules.
