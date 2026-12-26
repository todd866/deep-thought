# One bit to measure a pause

A row of 28 lights comes on. A reader sees only changes. It never hears
a clock tick in the background. How can it find out whether that row
stayed lit for one update or twenty-eight?

**Remember one bit.** Set it when the row fills. When a vacancy first
reaches the left edge, count the consecutive lit positions from the
right edge. Report that many hidden updates and clear the bit. If the
bit is clear, a vacancy at the left edge calls for no report.

The general result applies to a noiseless [reversible wire](WIRE_EVENTS.md)
with known lap length N and a view of k adjacent positions, N ≤ k ≤ 2N−2.
A cycle contains 2N ordered updates and at least one vacancy. No two
vacancies are N updates apart. The reader sees each newly changed row
once, in order. It starts on a genuine change and owes reports only for
full rows it has actually seen. Widths above N require extra delay
storage outside the wire.

[Can the reader itself run reversibly?](WIRE_REVERSIBLE.md) removes
the external change detector. It gives the exact extra observations
needed when the flag may only be updated by permutations.

## Two histories that force one bit of memory

Take four slots and read all four. The raw cycles are `11111110` and
`10110111`. Their first five arrivals are shown below.

| Arrival | First history | Second history |
| --- | --- | --- |
| 1 | **1111** | 1011 |
| 2 | 1110 | 0110 |
| 3 | 1101 | 1101 |
| 4 | 1011 | 1011 |
| 5 | **0111** | **0111** |
| Report at arrival 5 | 3 hidden updates | No report |

In the first history the full row persisted for four updates. Its first
appearance was recorded, leaving three silent updates. In the second
history no full row has appeared. The current input and its arrival
number agree. A reader with no retained state must give the same answer
to both. The same obstruction holds for every allowed N and k.

## The row carries the timing

Write L = 2N−k. The full row leaves the reader waiting for a vacancy.
The first vacancy enters at the right edge and moves left once per
arrival. While it is present, no update is silent. On the Lth change
after the full row it reaches position k−L, counting from zero. This
is the first time that position can be empty since the row filled.

Why is the answer at the other end? Immediately before the row filled,
the outgoing bit had to be zero. If the full view hid d shifts, the
original zero has travelled round the cycle to position k−1−d in the
reporting view. There are exactly d ones to its right. This also
bounds d between 0 and L−1. A report of zero means the full view
changed on the very next update. It differs from giving no report.

The algorithm is causal. It announces the length of an earlier wait
after a fixed number of **changes**. It cannot time a pause while
nothing new has arrived.

## Why the delay is sharp

Even a reader with unlimited history since startup can need all L
subsequent arrivals. Put L−1 zeros first, followed by k ones, then a
final bit which can be either zero or one. Both words are legal. They
give the same first 2L−1 arrivals. The full row is arrival L. One word
waits zero extra updates and the other waits one.

Any earlier answer would be wrong for one of these histories, even if
the only requested answer were the wait modulo an integer M ≥ 2. This
is a guarantee over all starting arrivals. A reader already familiar
with an earlier cycle may have further information.

The [divisor classification](WIRE_EVENTS.md#what-survives-until-the-last-observation)
describes every ambiguity lasting that long. The case of spacing one
alone forces the delay for every nontrivial modulus.

## What the one bit pays for

It records whether the present vacancy belongs to an outstanding
measurement. The known geometry, the supplied current row, the device
detecting changes, the circuitry counting trailing ones and the output
register are outside this memory count. The reader is allowed one
transition and one optional output per arrival. The lower bound applies
to reporting each full row's wait exactly L changes later. Other
reporting conventions can have different costs.

Nothing here provides an origin for the underlying updates or an
arrow of time. The result identifies a mechanism by which a particular
reversible system makes elapsed updates recoverable from changes.

## Checks

* [WireLag.lean](WireLag.lean) proves the wait bound and the reading
  from a single later row.
* [WireFlag.lean](WireFlag.lean) proves the Boolean reader correct at
  every arrival and rules out a stateless reader even with an arrival
  index.
* [WireLast.lean](WireLast.lean) derives and counts the ambiguous
  records, constructs witnesses and rules out earlier modular answers.
* [Python](wire_events.py) implements the transition in `flag_step`.
  [Tests](test_wire_flag.py) compare each report with withheld raw
  update indices through six slots, including startup, repeated cycles
  and streams without a full row.

```sh
sh atlas/check-wire-lag.sh
sh atlas/check-wire-flag.sh
sh atlas/check-wire-last.sh
sh atlas/check-tests.sh -p 'test_wire_*.py'
```
