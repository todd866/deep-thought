# The memory cost of reply order

[Immediate reports](CUE_RETURN.md) can clear a cue reversibly. Suppose
instead that up to d ≥ 1 writes can be outstanding. Each reply echoes
the **oldest** pending symbol. The controller gets the operation type
and symbol, with no position, age, clock, or length tag.

For P ≥ 2 possible symbols, the exact minimum number of internal states
for indefinitely many legal operations is

    P + P² + … + Pᵈ.

Each write and each reply is a fixed permutation for its symbol. A fixed
display must show the latest write immediately after writing. No readout
is required after a reply. The environment guarantees that replies match,
writes never overflow, and replies never underflow. All legal interleavings
are allowed. The controller need not enforce these conditions.

| Outstanding binary writes allowed | Newest replied first | Oldest replied first |
|---:|---:|---:|
| 1 | 2 | 2 |
| 2 | 4 | 6 |
| 3 | 8 | 14 |
| 10 | 1,024 | 2,046 |

## Why the queue lengths must be distinguishable

For each pending word q, let R(q) contain all internal states possible
with that word, including histories of different lengths. A write-only
path from empty to q gives an injection from R(empty) into R(q).
Draining q gives the reverse cardinal inequality. Since these sets are
finite, every legal edge maps its source set onto its target set. We can
therefore reason backwards even when the past operations differ.

If two nonempty words share a state, their newest symbols must match.
Undoing that write gives another shared state. Repeating either finds
a mismatch or reduces two distinct words to empty and a nonempty word
of length strictly below d. Now run a reply backwards on both, choosing
a symbol different from the remaining word's newest. This inserts the
same oldest symbol into both words. Their newest symbols now disagree,
contradicting the shared display.

Conversely use one state per nonempty word. Let the empty word share
the state of one full word. They have disjoint legal next operations.
For each fixed command, the legal transitions form a partial injection
and extend to a permutation. Requiring an independent empty indicator
would forbid this last identification.

## Comparison

With newest-first replies, the write can rotate a blank slot to the
front and swap blank with the incoming symbol. Its inverse, selected by
the echoed symbol, restores the preceding state. Pᵈ states suffice and
d consecutive writes force that many by [overwrite](OVERWRITE.md).
The difference is a consequence of order and access to the returning
symbol. No information is missing from the eventual replies.

[Lean](ReplyQueue.lean) proves the oldest-first result using a finite
invariant set for each queue. Reachable sets supply such an invariant
for any correct finite implementation. The newest-first comparison
uses the earlier write bound and the inverse construction above.

Run `atlas/check-reply-queue.sh` and `python3 atlas/test_reply_queue.py`.
The tests check every legal edge of 15 oldest-first constructions, inverse
collisions at binary depth two, and 12 newest-first controls.
