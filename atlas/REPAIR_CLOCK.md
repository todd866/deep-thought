# Can a clock prepare its own memory?

A clock has four phases. Flip its error flag once, anywhere in the
first 28 updates. The clock must keep reporting the correct phase
and restore the flag on every update.

**At the smallest possible capacity, the next clean update tells us
whether the flip happened in the first four ticks.** That answer is
forced across every reversible design satisfying the specification.
No individual disturbance is visible during the 28 protected updates.

The device needs 110 hidden states. A clean device at that capacity
returns to its ready state every four ticks. Run it from outside
that cycle and it can never enter the cycle unaided. This is a
specific limit on self-preparation even though the device can repair
its visible output.

[With more memory](REPAIR_ENTRY.md), the clock can generate a mismatch
and then return to the exact ready state. The fastest return takes
30 updates, including the mismatch.

## What is counted

[Repair without a clock](REPAIR_ARCHIVE.md) has one visible mismatch
bit and a hidden state h. Start with the bit clear and h at a fixed
blank. A disturbance flips the bit just before the update. A single
permutation of the bit and h acts at every step. It receives no
separate input telling it that a disturbance occurred.

Here the device must also display a clock phase computed from h. In
the proof the display at step t reads (N − t) modulo L, a cyclic
relabelling of an ordinary L-phase clock. The observer knows the
design horizon N. No step number enters the gate. We test every
prefix from 0 through N and allow any schedule of at most r flips.
The results below take 1 ≤ L ≤ N.

Let M(d,r) count binary words of length d with at most r ones.
The minimum number of hidden states is

$$
C(N,L,r)=\sum_{j=0}^{L-1}M(N-j,r),
\qquad M(d,r)=\sum_{a=0}^{\min(d,r)}\binom da.
$$

| Clock period | Separate clock and archive | Joint minimum | First block reported on update 29 |
| ---: | ---: | ---: | --- |
| 1 | 29 | 29 | Tick 1 |
| 2 | 58 | 57 | Ticks 1–2 |
| 4 | 116 | 110 | Ticks 1–4 |
| 7 | 203 | 182 | Ticks 1–7 |
| 14 | 406 | 315 | Ticks 1–14 |

These counts are for N = 28 and r = 1. The column on the right
describes the mismatch bit when update 29 has no new disturbance.
The clock need only be correct through update 28. State counts do
not directly give gate counts, heat costs or physical memory sizes.

## Why storage can be shared

In phase j the longest possible past has N − j updates. Run the
permutation backwards from a corrected output. Each inverse step
reveals one disturbance and the preceding hidden state. So every
allowed history of that length needs its own state. Different phases
cannot share a state because they display different readings. Adding
gives the bound. The same argument recovers the initial blank. If
B different hidden states can each serve as the blank for this gate
and display, the store must contain at least B times C states.

For the four-phase example the phases need 29, 28, 27 and 26 states.
To realise the bound, give each phase a record of its own maximum
length. Fill unused older positions with zeros. Shift in each new
disturbance. At the wrap from phase 0 to phase L−1, remove the
oldest L positions before appending the new bit. They are all zero
on every required wrap. Each corrected destination has a unique
incoming edge. Complete the remaining edges bijectively onto the
mismatch states.

A uniformly sampled hidden register, given a clear bit, is therefore
ready with probability at most 1/C. That probability is attained.
Sampling along the prepared clean orbit is a different experiment.
There the blank occurs once per L updates. A stationary law can be
concentrated on that orbit, so the uniform bound cannot be applied
to arbitrary stationary preparations.

## Why the first block reappears

At the minimum every state is used at the longest history of its
phase. Every corrected output already has an assigned predecessor.
After step N a clean step can still succeed precisely when the
current state could also have been reached at step N − L. For this
to happen the oldest L disturbances must take the blank back to
itself. The rest of the history can then be replayed unchanged.

There is exactly one such return word P of length L. Its number of
ones is bounded by

$$
|P|_1 \le r - \min(r,N-L).
$$

To see why, start with a length N − L history containing as many
flips as possible. Its phase is zero. The same state has a length N
history, and running backwards first recovers the shorter history
and then P. Both portions together must respect the budget.

When r ≤ N − L, P consists entirely of zeros. The next mismatch is
therefore the logical OR of the first L disturbances. The clean
return has exact period L because the intervening phases differ.
Every point on the cycle already has its unique predecessor on the
cycle. This proves the obstruction to entering it from elsewhere.

**Dense disturbances change the prediction.** At N = 4, L = 2 and
r = 3, choose P = 01, written oldest first. The first four clean
updates can then be followed by a mismatch. Flipping only on tick 2
prevents that mismatch. The device is still optimal.

More generally any P satisfying the weight bound works. Pad the
record at time t with s copies of P, where N − t = sL + j and j is
the displayed phase. At each wrap remove exactly P. With nonzero
padding and s ≥ 1 the record weight is at most
t + s|P|₁ ≤ N − L + |P|₁ ≤ r. For zero padding the input budget
suffices. This construction is a paper argument with executable
checks. Lean proves attainment with zero padding and the necessary
comparison rule for every minimum device.

## Checks and limits

[RepairClock.lean](RepairClock.lean) builds on
[RepairArchive.lean](RepairArchive.lean). The results include the
multiple-start bound, an attaining permutation, the comparison and
sparse echo laws, uniqueness of the blank, the clean return and the
no-entry theorem. The [executable model](repair_clock.py) also
implements nonzero padding. [Tests](test_repair_clock.py) construct
all allowed paddings through N = 5. Independently they enumerate
corrected edges through N = 4, assigning state names on first use.
Permutations of the leftover mismatch outputs cannot affect this test.

The initial orbit and order of updates are supplied. The result
constrains how much memory an internal periodic clock can share with
a reversible computation. It leaves open how a physical system
acquires its preparation or an ordering of events in the first place.

~~~sh
sh atlas/check-repair-clock.sh
sh atlas/check-tests.sh -p 'test_repair_clock.py'
~~~
