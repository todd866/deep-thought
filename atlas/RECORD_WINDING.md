# Local agreement can hide a global computation

Divide 3k named bits into three banks A, B, C of k bits each, k ≥ 1.
Keep exactly the snapshots whose three bank parities lie on the cycle

    000 → 100 → 110 → 111 → 011 → 001 → 000.

The arrows choose a sign convention. Both directions are allowed in
the static graph, whose edges change one bit. Attach a square whenever
two different bit flips are legal in both orders. For a completed write
history use only moves from zero to one, starting empty and ending full.

**Every legal square gives the same computation along both routes.
Yet the same completed record supports exactly k+1 different signed
displacements on this cycle.** The winding can be stored with k+1
additional states, and fewer cannot retain all those distinctions.

## What small views miss

Project the static catalogue onto any proper subset of coordinates.
Every binary pattern occurs. Even if just one bit is missing, the two
fully determined bank parities can always be extended on the six-cycle.
The omitted vertices 010 and 101 disagree in every coordinate.
This is a support statement. Frequencies can still reveal the constraint.

All allowed snapshots can be reached with reversible moves. First reach
the target parity along the cycle. Any remaining differences come in
pairs in each bank. Flip such a pair one bit at a time if that bank
is accessible at the current vertex. Otherwise take one neighbouring
edge, flip the pair there, then undo that neighbouring move. The missing
bank changes between consecutive cycle vertices.

Some snapshots require such a detour. For k = 2 the snapshot containing
only both B writes is allowed but neither first B write is legal at 000.
The full projection claim uses the static catalogue, not the subset
reachable from empty by writes alone.

## Why the local test misses winding

Assign +1 or −1 to each edge by its projected direction, and sum along
a path. Every two-step route has sum between −2 and 2. Routes sharing
endpoints have equal sums modulo six, hence equal sums as integers
for two steps. Backtracking contributes zero. Thus replacing one side
of any filled square by the other preserves displacement.

In contrast, three forward steps and three backward steps from 000
both reach 111. Following one path and returning along the other winds
once. In the full graph these paths can use the very same three bits.
Their six-edge loop cannot be reduced by backtracking and square moves.
Equivalently the parity map onto a circle extends over every attached
square, and this loop has degree one. No classification of the entire
fundamental group is needed.

The [concurrent catalogue](CONCURRENT_CLOCK.md) used all ideals of a
partial order and a fixed operation per event. Here global constraints
remove intermediate configurations, and the update depends on the
current parity as well as the bit being changed. Local exchanges can
no longer connect every pair of schedules.

## Exact amount of missing memory

Each completed history has 3k steps. Its signed sum d lies between
−3k and 3k and is congruent to 3k modulo six, since the destination
is 000 for even k and 111 for odd k. Therefore

    d = 6j − 3k,    j = 0,…,k.

Each half turn, in either direction from either antipode, changes each
bank once. Take j positive half turns and k−j negative ones, using a
fresh bit from each bank on each turn. All are monotone writes and
attain the displayed values. For 15 bits the six sums are −15, −9,
−3, 3, 9 and 15. Differences divided by six count relative windings.

Number cycle vertices from 0 to 5 in the displayed order. Increment
a register on crossing 5 to 0, decrement on 0 to 5, and leave it fixed
otherwise. All updates are reversible modulo k+1. With initial value
zero, the integer crossing count s satisfies d = current vertex + 6s
by telescoping. Even at an intermediate snapshot the possible values
of s span at most k, since |d| ≤ 3k. Their residues therefore identify
them uniquely given the visible vertex. At the terminal snapshot all
k+1 residues occur, forcing at least k+1 states for exact recovery.
This counts winding classes, not individual histories. Unlimited
backtracking loops would require unbounded memory for integer winding.

The hidden register makes this a model of path-dependent computation.
The constraint alone does not force a physical system to remember its
path. The result states the memory needed if subsequent behaviour is
to distinguish all these paths by winding.

## Checks

[Lean](RecordWinding.lean) checks square equality, endpoint arithmetic,
the signed totals of the witness words, seam update, modular separation,
half turns and parity projections. [Audit](check-record-winding.sh).
The graph and memory arguments above assemble these facts on paper.
[Tests](test_record_winding.py) check every proper single-bit omission
and square through k = 4, propagate all reachable displacements through
k = 5 and check explicit histories through k = 100. [Code](record_winding.py).

[Loop memory](LOOP_MEMORY.md) counts the independent loops lost by projection and separates histories of identical winding.
