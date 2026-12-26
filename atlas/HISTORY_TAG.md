# Trading reply addresses for hidden history

With binary messages and capacity d ≥ 2, a [queue-based tag](REPLY_ADDRESS.md)
needs d values for arbitrary reply order. Allow the tag selector to see
the controller state as well. Then **two tag values and 2ᵈ controller
states are necessary and jointly sufficient** for indefinite operation.

The controller displays each incoming write correctly. It does not have
to display the pending queue, validate the replies, or identify the
message removed. The environment manages the real queue. Each reply
carries the actual echoed bit plus the auxiliary tag. As before, each
fixed command acts on the controller by a permutation.

## How one auxiliary bit works

Store the writes on a padded stack, newest first. At every physical
deletion, whatever its position, select the current stack top as the
tag and undo the write of that bit. The stack and the pending queue
agree in length. Their contents can diverge. The controller can ignore
the actual echoed bit because the task requires correct output only
on writes. The selector needs access to the stack top or a synchronised
copy. No claim is made that the selector itself runs for free.

For instance, write 0 then 1, and remove the older 0. The pending bit
is 1 but the stack top is 0. Writing 1 alone leaves the same pending
queue and a stack top of 1. The identical next deletion has different
tags. This is exactly the access that the queue-only theorem excludes.

Full write bursts still require 2ᵈ distinct controller states. With only
one tag value the adaptive model reduces to the previous queue-only
model, which rules it out. These bounds match the stack construction.

## How much can be hidden behind a single pending queue?

Write d bits containing exactly j ones, then remove all the ones.
The remaining queue is always d−j zeros. Let H count possible controller
states for that queue and K be the number of tag values. Then

    H × Kʲ ≥ binomial(d,j).

Distinct write words give distinct full states by reading and reversing
the writes. From a final controller state and the j tags we can undo all
the removals because the echoed symbols were all ones. Thus every word
needs a distinct pair of final state and transcript. The transcript
is a counting device and need not be stored in the controller.

| Writes | Removed ones | Remaining queue | Minimum implied H with binary tags |
|---:|---:|---|---:|
| 12 | 4 | 8 zeros | 31 |
| 60 | 20 | 40 zeros | 3,997,654,444 |

The last column gives lower bounds, not a claim of attainability for each
queue. The second row follows by exact integer division of 4,191,844,505,805,495
by 1,048,576 with upward rounding. H is part of the controller's total
state space. It is not additional memory on top of 2ᵈ.

[Lean](HistoryTag.lean) proves the capacity theorem, the binomial bound
and the first row. Run `atlas/check-history-tag.sh` and
`python3 atlas/test_history_tag.py`. Python checks both rows, the inverse
laws and all reachable queue/register pairs through depth five using a
Gemini-assisted breadth-first search.
