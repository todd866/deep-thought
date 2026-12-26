# When memory cannot replace a reply address

Let d ≥ 1 be the maximum number of outstanding symbols, drawn from
an alphabet of size P ≥ 2. Allow a reply to remove **any** pending
symbol. It echoes the symbol and a tag. The tag may depend on the entire
current queue and the chosen occurrence. There are no other inputs.

For indefinitely many legal operations, a reversible controller exists
within the two budgets exactly when

* internal states ≥ Pᵈ,
* available tag values ≥ d.

Both minima are attainable together. No larger finite state space can
compensate for fewer tags. This is a worst-case alphabet bound. The
position tag takes ceil(log₂ d) bits with fixed-width binary coding.

## Why old histories do not solve the problem

Use the [ordered reply model](REPLY_QUEUE.md) with a permutation for
each write symbol and each reply pair. Only the newest write must be
displayed immediately after writing. The environment guarantees valid
operations, including the choice of tag. No timestamps, hidden channels
or external scratch registers are supplied.

Let R(q) contain all states associated with pending queue q. A sequence
of writes takes empty to q and a sequence of replies drains q. Both
paths are injective. Finiteness forces equal cardinalities throughout,
so every legal edge is onto its target set. Two different words of the
same length have disjoint state sets. Read their newest symbols and
undo common writes until a difference is exposed. Full queues alone
therefore require Pᵈ states.

Take d full queues, each with a single A at a different position and
all other entries B. Reply to A. The residual queue is always B repeated
d−1 times. If two of these replies carry the same tag, undoing that
same permutation from any state of the residual queue puts it in both
source sets. Their disjointness makes this impossible.

## Attainment

Store the newest symbol first in a length-d register, padding unused
slots with one of the alphabet symbols. A reply gives its current index.
Swap the echoed symbol with the padding symbol at that index, then rotate
the suffix left. Writing is the inverse of deleting at index zero. These
are permutations even on states that never see a given command. Lean
constructs the permutations by extending the corresponding partial maps.
The Python implementation uses modular subtraction and addition instead
of swaps. Neither needs a dedicated blank symbol.

| Binary messages, d = 3 | Reply tag | Minimum states |
|---|---|---:|
| Newest first | None | 8 |
| Oldest first | None | 14 |
| Any order | None | No finite solution |
| Any order | Three values | 8 |

The first two rows use [the earlier result](REPLY_QUEUE.md). The tag
can be an index relative to the other pending events. Absolute time is
unnecessary. Generating that index may require memory in the environment.
The theorem does not cover a tag chosen using private controller history.

[Lean](ReplyAddress.lean) proves the two bounds and joint attainment.
Run `atlas/check-reply-address.sh` and `python3 atlas/test_reply_address.py`.
