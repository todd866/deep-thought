# Where a reversible synchroniser keeps the lost offset

Two clocks each have q phases. Allow any initial phases and any of b
prepared memory values out of H. One fixed permutation of the full state
acts at every step. From the first update through update T inclusive,
the offset must lie in a specified set of k acceptable differences.
Here 1 ≤ k ≤ q, b ≥ 1 and T ≥ 1.

The **exact minimum hidden state count** is

    H = b + ceil(b(q−k)T/k).

For exact agreement and one prepared blank this is 1+(q−1)T. With 24
phases, one update requires 24 states. A thousand consecutive updates
require 23,001 states, or 15 bits. If every hidden state is an allowed
start, guaranteed capture is impossible for k < q even for one update.

## Why duration matters

Call a state good if the current offset is acceptable. There are qkH good
states. Start every initially bad prepared state and mark its next T
positions. None of these marks coincide. At equal ages invert the update
to recover the start. At unequal ages cancel the shorter history. This
would put an initially bad start inside another trajectory's guaranteed
good interval.

Now mark the time-T images of all initially good prepared states. These
are distinct and avoid the previous marks by the same cancellation.
Consequently

    q(q−k)bT + qkb ≤ qkH.

This proof allows the law to use absolute phase and even to change the
reference clock. The stronger conclusion is a decoding result. Given the
full state during the guaranteed interval and the promise of a bad start,
both the original state and the elapsed number of updates are unique.
The duration cost comes from using the same reversible law repeatedly.

## Attaining the bound with moving clocks

Use the coordinates (reference phase, offset, memory). Advance the reference
by one modulo q. Independently permute the other two coordinates as follows.
For each bad prepared pair allocate T distinct good pairs with unprepared
memory. Use disjoint allocations. Exactly k(H−b) good pairs are available,
which suffices by the formula. Form a cycle through the bad pair and its T
assigned pairs in order. Fix all remaining pairs, including every good
prepared pair. The second phase is the new reference plus the new offset.

This bijection is unchanged by a common rotation of both clocks. At exact
agreement the clocks keep advancing together. A captured bad start returns
to its original offset at update T+1. No finite closed permutation can
capture an initially bad state forever because it eventually revisits it.

If an external controller applies a capture permutation once and then
switches to advancing both clocks, only the one-step memory is needed
inside the clocks. That comparison excludes the controller that remembers
when to switch. The autonomous bound counts all internal memory and assumes
a common update, unrestricted permutations and guaranteed immediate capture.
It is a state-count result. A heat cost or a physical mechanism producing
the common updates would require additional assumptions.

[Lean](LockDuration.lean) proves the no-collision lemma and the general
packing inequality for arbitrary finite state spaces. The substitution of
clock counts and constructive upper bound are on paper. [Tests](test_lock_duration.py)
check 1,260 parameter choices, all smaller permutations in four tiny cases
and a full moving-clock example. [Audit](check-lock-duration.sh).

See also [autonomous sensing](ARROW_TIMER.md) and [passive clock reading](SYNC_COUNTER.md).

[Stationary lock durations](LOCK_TAIL.md) extend the counting argument to probability spaces and compare entry with observation at a random tick.
