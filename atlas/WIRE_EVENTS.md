# How long was the silence?

A reader watches a row of lights on a [reversible wire](WIRE_CLOCK.md).
It writes down the row each time it changes. It has no timestamp and
no count of the updates between changes. Can it reconstruct the waits?

**For the 28-slot wire, 27 adjacent lights can leave the answer
ambiguous forever. With all 28 lights, 56 consecutive changes always
suffice. Some histories require all 56.** Yet no intrinsic phase clock
common to these histories can advance once at every change of the row.

The distinction is between counting registrations and learning how
many updates a registration represents.

[One bit to measure a pause](WIRE_FLAG.md) describes a reader which
recovers each hidden wait without reconstructing the cycle.

## A small example

Use a four-slot model. Each raw string below is a complete eight-update
cycle starting at an arrival. Read four consecutive bits at a time,
wrapping round and dropping consecutive repeats, including across laps.

| Raw cycle | First seven registered views | Eighth |
| --- | --- | --- |
| `11011111` | `1101 1011 0111 1111 1110 1101 1011` | `0111` |
| `11011110` | `1101 1011 0111 1111 1110 1101 1011` | `0110` |

In the first history the full row stays lit for four updates. In the
second it lasts for one. The eighth arrival resolves a difference in
the past.

## What the observer knows

The known lap length is N ≥ 2. The post-write occupancy word w repeats
after 2N updates, has at least one vacancy, and never has two vacancies
N steps apart. The [relay proof](PulseOccupancy.lean) gives the source
of these restrictions. The all-occupied word produces no events.

A view of width k reads the ordered bits from w(t) through w(t+k−1).
On the physical loop, reading adjacent slots from oldest to newest gives
this order with a fixed delay. Widths above N require a longer observation
buffer. The first view is itself a change from its predecessor. A reader
switched on halfway through a pause would lack that alignment.

## Recovering the waits

For N ≤ k < 2N put L = 2N−k. **The exact worst-case number of arrivals
needed to recover the aligned word is 2L.** At k = 2N one view suffices.

An unchanged view requires k+1 equal bits. These cannot all be zero
because two would be N apart. Only an all-ones view can hide a wait.

* If none of the first L views is full, the first L shifts each take
  exactly one update. The initial view and the L incoming bits cover
  the entire cycle.
* Otherwise let m be the zero-based index of the first full view.
  Its departure brings in a zero. This zero stays in the window for
  at least L shifts, so the next L arrivals supply L consecutive
  incoming bits. Append these to k ones. This recovers a complete
  cycle starting at the **last** full view. Count the trailing ones
  in the reconstructed cycle. Each is one silent shift, since the bit
  immediately before the **first** full view was zero. Rotate back
  by that count plus m to align with the first recorded arrival.

The highest index used is m+L ≤ 2L−1. The two histories can have
different hidden arrival times throughout this argument.

**Why the bound is sharp.** For L ≥ 2 set s = L−1. Using zero-based
positions, place a single zero at s−1 in an otherwise occupied cycle.
In the second word add another zero at 2N−1. Their circular separation
is s < N. Both words start at an arrival. They agree through the first
full view at index s. On departure both reveal a zero followed by s−1
ones. The next incoming bit is one in the first word and zero in the
second. That is arrival 2L. For L = 1, use a zero at position zero and
optionally one at the final position. The first view misses precisely
that final bit.

**Below half a cycle.** Compare N zeros followed by N ones with N−1
zeros followed by N+1 ones. At any fixed k < N, each run is at least k
long. Each emits exactly the same sequence of mixed and uniform windows
as its counterpart after repeats are removed. Start at entry into the
all-zero view. The first wait differs by one update. Every future
registered view agrees. This counterexample concerns adjacent taps.

## What survives until the last observation?

One arrival short of guaranteed recovery, **the possible hidden waits
are exactly the positive divisors of 2N−k−1**, provided N ≤ k ≤ 2N−2.
Each divisor gives one ambiguous record, shared by exactly two aligned
words. One word has no silent shift. The other has that many silent
shifts in its full view.

For the 28-slot wire with every slot visible, 2N−k−1 = 27. Of all
possible records of 55 consecutive arrivals, precisely four leave any
doubt. The alternatives are a wait of zero versus 1, 3, 9 or 27 hidden
updates. The 56th arrival resolves every case.

**Derivation.** Put n = L−1. We have 2L−1 arrivals, indexed from 0
through 2L−2. If the first full view occurs earlier than index n,
there are at least L further arrivals and the recovery argument already
applies. If it occurs later or never, the first L shifts are visible.
Thus ambiguity requires the first full view at index n.

The first n shifts are then visible. They fix a prefix x of length n,
ending in zero, followed by k ones. Only the last raw bit b remains
unknown. Both choices of b are legal since all possible zeros fit in
n+1 ≤ N consecutive positions across the wrap. Both start at an
arrival and first reach the full view at n. The prefix ends in zero,
so every earlier view includes a vacancy. The preceding
view at the origin differs because a silent shift would require a full row.

Number x from 1 through n. Extend it by a zero at position 0 and ones
beyond n. Let d be the position of its first zero within the prefix.
For b = 0 the next n incoming bits read x from position 0. For b = 1
the full view lasts d extra shifts, so they read x from position d.
The first incoming zero keeps these shifts visible. The readings agree
exactly when

$$
x(t) = x(t+d) \qquad (0 \le t < n).
$$

Since x(0) is zero and positions 1 through d−1 hold ones, the zeros
through n are precisely the multiples of d. The last position n is
zero, forcing d to divide n. Conversely, for every divisor d, repeating
d−1 ones then one zero fills the prefix and satisfies the equality,
including the extension past n. Distinct spacings give different first
views. The following arrival distinguishes the two words since x(n)
is zero and x(n+d) is one.

This is a divisibility rule for ambiguity in a finite observation
protocol. It follows from the overlap of two readings of the same
prefix. It does not assume prime frequencies or a physical principle
selecting them.

## Can each arrival itself be one tick?

An intrinsic M-phase clock assigns a phase to the current shifted word,
stays fixed on silent updates and advances by one modulo M at each
change. Starting a separate counter at observation time would supply
extra state. We even allow the phase rule to inspect the entire word.
The same rule must work on every changing word.

| Width | Possible M ≥ 2 for N = 4 modulo 8 |
| --- | --- |
| 1 | 2 |
| 2 through 2N−2 | None |
| 2N−1 and above | 2, 4, 8 |

One bit alternates on changes. A single vacancy per cycle gives just
two changes. For the middle widths, compare one vacancy with two
consecutive vacancies. The counts are k+1 and k+2. After a complete
cycle the phase must return to its starting value, so M must divide
both counts. No M ≥ 2 does. With at least 2N−1 taps a silent shift
would make the entire word constant. The [eight-phase theorem](WireClock.lean)
then applies, with two successive views sufficient at width 2N−1.

A wider reader can always ignore extra taps and count changes at one
tap. The obstruction concerns a clock required to tick at **every
change of the joint view**. At width N we can instead recover the
[underlying phase](wire_clock.py), allowing it to advance several steps
between successive arrivals.

The model assumes ordered reversible updates, noiseless observation,
known orientation and known cycle length. It gives a retrospective
count in update units. It supplies neither physical seconds nor an
origin or direction for time. The bound counts views of k bits each.
It places no energy cost on monitoring or storing them.

## Verification

[WireEvents.lean](WireEvents.lean) proves the intrinsic clock
classification and the restriction on silent views.
[WireRecovery.lean](WireRecovery.lean) constructs the arrival indices
from a live word starting at a change and proves the 2L sufficiency
bound by uniqueness. [WireDivisor.lean](WireDivisor.lean) proves the
classification and divisor count for the prefix equation.
[WireLast.lean](WireLast.lean) now proves the reduction in both
directions, realises all candidate pairs and counts the actual
ambiguous records. For N ≤ k ≤ 2N−2 it also proves the lower bound on
recovery. The width 2N−1 example and sub-half-width obstruction remain
paper proofs.

[The executable decoder](wire_events.py) and
[tests](test_wire_events.py) check them, exhaust all legal aligned
arrivals through five slots and exercise actual packet trajectories
for four path depths. Grouping raw histories by their records through
seven slots confirms the exact pairs for every eligible width. The
decoder receives no hidden indices.

```sh
sh atlas/check-wire-events.sh
sh atlas/check-wire-recovery.sh
sh atlas/check-wire-divisor.sh
sh atlas/check-wire-last.sh
sh atlas/check-tests.sh -p 'test_wire_events.py'
```
