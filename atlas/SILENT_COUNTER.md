# A tick and a pause can leave the same record

Use the [affine controls](AFFINE_DEPTH.md) on N positions. A adds one,
B multiplies by a unit r, and words compose with the leftmost operation
outermost. Fix a depth d ≥ 1. After each complete command the observer
saves all cumulative counts of ordered subsequences of length at most d,
including those crossing command boundaries. The observer knows N, r,
the code and the starting phase, but cannot see the command labels,
positions of individual operations or register itself.

Two equal-length command words can give exactly the same observations
while implementing these two reversible instructions.

* Pause leaves the register unchanged.
* Tick advances the register by z = (r−1)^d modulo N.

The phase repeats after P = N / gcd(N,(r−1)^d) ticks. Among all commands
indistinguishable at depth d from a command acting as the identity, the
period of every command divides P. If P = 1 no distinct tick is possible.

## What the observer misses

Choose N = 15, r = 4 and d = 2. The tick adds 9 and P = 5. Starting
from zero, a run of ticks visits 0, 9, 3, 12, 6, 0. A run of pauses
stays at zero. Any pattern of the two gives the same sequence of public
observations when sampled at the same command boundaries. The public
counts themselves grow. It is the difference between schedules that
vanishes from the record.

At a fixed horizon m the minimum number of additional states required
to recover the final phase exactly from the record is

    min(m+1, P).

Indeed, all tick counts from 0 through m can occur. Two counts give the
same final phase precisely when congruent modulo P. Retain the count
modulo P for the matching upper bound. For five phases the memory cost
saturates after four commands even if the public archive grows indefinitely.
This is state capacity for a device given the underlying schedule during
encoding. No computation on the public archive alone recovers the missing
phase when more than one is possible.

## Proof and limits

The two words from the affine exchange construction act as translations
by a and b with a−b = z. Append the same number of As to subtract b from
both translations. Equality of pattern counts survives concatenation,
giving agreement at every boundary. Conversely, equality of counts fixes
the linear part of the action and confines the difference in offsets to
multiples of z. Hence any command matching a pause acts as translation
by a multiple of z.

A record taken after every elementary operation exposes the history by
differencing its letter counts. The construction uses an ordered sequence
of supplied commands. It measures the number of tick events modulo P,
without assigning a duration to a command. It supplies neither a mechanism
selecting the ticks nor an irreversible arrow of time.

[SilentCounter.lean](SilentCounter.lean) proves existence, maximality,
period, agreement for every prefix of commands, the display law and the
two memory bounds. The fixed-length encoder in enough is defined on
length-m schedules. It extends to arbitrary inputs by assigning state
zero elsewhere since P is positive. Run atlas/check-silent-counter.sh
and python3 -B atlas/test_silent_counter.py.
