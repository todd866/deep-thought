# A clock in a single wire

A sensor at one fixed place reports one bit per update. It sees whether
a packet is present. It cannot inspect the contents, see the far wire,
or tell when the [writing signal](PULSE_TRAIN.md) passed.

**Every changing record from this sensor supports an eight-phase clock.**
For a wire of N slots, a single decoder that must work on every such
record needs exactly 2N consecutive samples. The decoder needs no launch
marker. A constant record cannot tick.

With the launch alignment supplied, the same 2N samples recover all N
stored ternary values. On the three-site path the previous reader had
729 possible command histories. This one recovers all 3²⁸ memories
from 56 aligned bits.

What if the reader stores only changes? [How long was the silence?](WIRE_EVENTS.md)
derives when the missing update counts can be recovered from the record.

## What the sensor sees

After writing, each slot revisits its sender once per lap. The sender
sees the same pair a on successive visits. It exchanges empty with a
and leaves the complementary packet b alone. The sensor watches the
near wire after this exchange. A packet that contains a blank symbol
still counts as occupied.

| Stored value | First visit | Second visit | Program action at an active phase |
| --- | ---: | ---: | --- |
| 0, empty | 1 | 0 | Keep |
| 1, packet b | 1 | 1 | Reverse |
| 2, packet a | 0 | 1 | Suppress |

Every assignment of these three pairs is writable by a finite passing
signal. The output repeats after 2N updates and never has two vacancies
N updates apart. These conditions characterise the possible records
exactly, even after rotating the starting point.

If we know which arrival begins playback, pair sample t with sample
t + N. The table gives the initial value in slot N − 1 − t. One fewer
sample can miss the only distinction between a full record and a record
whose last bit is zero.

## What survives an unknown start?

Suppose the same observation begins at an arbitrary point. The reader
knows N, the order of the samples and which ones are consecutive. It
must output a phase that advances by one modulo M for every one-place
slide of its window. The phase at launch can vary between records.

For the present geometry N = 8D + 12, where D is the path depth.
Write N = 4q with q odd. For M ≥ 2 and a window of H samples the exact
condition is

$$
M \mid 8 \qquad\text{and}\qquad H \ge 2N.
$$

**Why eight?** A period p that is not divisible by eight has a multiple
that is 4 modulo 8. Multiply that multiple by q. The resulting shift is
N modulo 2N. A vacancy would recur at the opposite position, which the
swap rule forbids. Thus every period of a changing record is divisible
by eight. The repeating pattern `01111111` is itself legal, so any
universal phase count must also divide eight.

**How to read it.** Take a complete two-lap window. Find the
lexicographically least cyclic rotation with 0 ordered before 1.
Report the negative of its starting index modulo eight. If the minimum
occurs more than once, the starting indices differ by a period, so
they agree modulo eight. Sliding the window forward by one advances
the reported phase by one. For example, the repeated pattern
`01111111` gives phase zero. Slide once to `11111110` and it gives
phase one.

**Why two full laps?** Consider three cyclic records with a vacancy at
the first position, at the last position, or at both. All remaining
positions are occupied. In a window missing the last sample the first
and third records agree. Slide one place and the second and third
agree. But sliding the first record gives the second. A rule advancing
on all three would have to give the second record the same phase as
its own successor. This rules out every shorter window, even for a
two-phase clock.

## A clock can be silent about computation

Write 2 into every slot. Occupancy alternates between an empty lap and
a full lap. The phase decoder works. The comparison driving the program
issues **zero commands** throughout playback.

Write 1 into every slot instead. Occupancy is constant. The program
runs with the sign of the ordinary command count reversed, six net
steps per two laps for D ≥ 2 and two for D = 1.

Neither the existence of a visible clock nor its absence settles
whether this particular computation is running.

## What the theorem assumes

The result uses the ordered updates of a reversible model, a known
loop length and one sample per update. Eight comes from the factor
of two in the chosen loop lengths together with the restriction on
opposite vacancies. A different family of lengths can give a different
answer. This is a relative clock. It supplies no elapsed duration in
seconds, unique launch event or preferred direction of time. A single
vacancy per cycle already looks identical under reversal up to rotation.

The bound concerns the observation window. It is not a lower bound on
the physical storage of every possible streaming implementation. The
one-bit sensor is the smallest nonconstant alphabet. It still requires
access to packet presence, a distinction the original program reader
discards.

## Verification

[WireClock.lean](WireClock.lean) proves the abstract phase and window
bounds. [PulseOccupancy.lean](PulseOccupancy.lean) proves that the actual
relay realises the entire language, the sharp memory recovery bound and
both examples separating clocks from commands. The Lean existence
proof chooses a common representative for each rotation class.
[wire_clock.py](wire_clock.py) implements the least-rotation rule and
aligned recovery. [The tests](test_pulse_occupancy.py) check exhaustive
four-slot examples, ties, invalid records and raw relay trajectories.

```sh
sh atlas/check-wire-clock.sh
sh atlas/check-pulse-occupancy.sh
sh atlas/check-tests.sh -p 'test_pulse_*.py'
```
