# How much memory can a passing signal write?

Start with empty wires. A short pulse passes a reversible sender, briefly
changing the signal it transmits. The clock keeps running exactly as
before. Many cycles later, the machine still performs a different
computation.

**On a three-site path there are 22,876,792,454,961 possible wire memories
and just 729 possible future command histories. Each history is compatible
with exactly 31,381,059,609 memories.** These counts include the entire
future of one fixed reader, with the same clock preparation and the same
starting phase. A direct inspection of the wire could distinguish more.

## What physically makes the difference?

In the [relay](PULSE_RELAY.md) each end of the clock sends its older and
current symbols around a loop. When a slot returns to the sender, the
sender swaps an empty slot with a packet equal to the local pair. Other
packets pass through unchanged.

Add a moving binary signal to the near sender. A passing 1 complements
the pair seen by the sender, leaving blanks untouched. A 0 leaves the
ordinary rule in force. The clock itself never sees this change.

The loop length N matches the period of the clock. The same slot therefore
meets the same pair a one lap later. Write b for its complement. The
exchange rule prevents two consecutive blanks at an occupied clock site,
so a and b differ. The two possible actions on this slot are the swaps
(empty, a) and (empty, b).

| Passing bits on successive visits | Slot after two visits from empty | Later effect on that phase |
| --- | --- | --- |
| 00 | Empty | Keep the command |
| 10 | Complement b | Reverse the command |
| 01 | Original a | Suppress the command |
| 11 | Empty | Keep the command |

For example, 10 puts b in an empty slot. On its next visit the sender
tries to exchange empty with a. It leaves b alone. The packet now
changes future comparisons whenever that phase is read.

Two different swaps in succession cycle the three states. Reversing
their order reverses this cycle. Each slot thus adds 0, +1 or −1
modulo 3 in a two-lap block, according to the passing bits. The same
block acts bijectively on existing memories. It cannot reset two unknown
memories to a single state.

## A test using one pulse

Take a path of depth three with initially equal endpoint bits. A lap
takes 36 ticks. A pulse on the first tick changes the later net program
count from +6 to +4. Delay that same pulse by 36 ticks and the later
count is +5. Supply both pulses and the count returns to +6.

These are exponents of a supplied reversible operation per subsequent
72 ticks. The program can also move while the signal is being written.
Its state at the end of writing is carried into playback. The counts
describe what happens to that state from then on.

## Why the two capacities diverge

For a path of depth D ≥ 1 the clock period is N = 8D + 12. Choose the
passing bits independently for the N slots during two laps. Every string
of N ternary values is reachable. There are exactly **3^N wire states**
at this fixed stage of the experiment. A quiet pair of laps preserves
each of them, although the packets move within each lap.

The [endpoint comparison](PULSE_ENDS.md#a-comparison-that-drives-memory)
fires only when the near site repeats a bit and the far site alternates.
For D ≥ 2 this happens at six phases per clock period. For D = 1 there
are two. One way to count the phases is to show that every nonzero
comparison has the same sign, then take the absolute value of their
already established sum.

The reader can keep, reverse or suppress each of these commands. At
other phases the baseline command is zero and all three choices give
zero. The far wire is empty on the second pass. The two-lap command
sequence then repeats indefinitely.

| Depth | Period N | Reachable memories | Future command histories | Memories per history |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 20 | 3²⁰ | 9 | 3¹⁸ |
| 2 | 28 | 3²⁸ | 729 | 3²² |
| 3 | 36 | 3³⁶ | 729 | 3³⁰ |
| D ≥ 2 | 8D + 12 | 3ᴺ | 729 | 3^(N−6) |

The timing of each command is part of a history. Summing a history
for D ≥ 2 leaves just 13 possible net counts, every integer from −6
to +6. A program of finite order may distinguish even fewer.

There is also an intervention test. Write the same additional two-lap
signal into two memories, then compare their subsequent quiet outputs.
The two outputs agree exactly when they agreed before. Adding the same
ternary value to both entries preserves equality at each active phase.
Revealing an invisible distinction requires changing what the reader
can sense, or how the hidden slots are coupled to the active ones.

A [packet-presence sensor](WIRE_CLOCK.md) can read the missing
distinctions. It needs just one bit per update for two aligned laps.

## Where the asymmetry enters

The input is a prepared finite pattern on a doubly infinite line.
Each update shifts the line by one site. The signal leaves the sender
and is still present elsewhere. The full transition is a permutation,
including the line, clock and wires. This is a local example of a
transient interaction writing a reusable memory in a reversible system.

The example supplies the wiring, the incoming pattern, the blank
initial wires and the synchronised launch. It does not derive spontaneous
organisation, an irreversible thermodynamic record or a preferred time
direction. An isolated finite input loop could bring the signal back.

## Verification

[PulseTrain.lean](PulseTrain.lean) proves the clock and input projections,
the two-swap law, reachability, capacity, and persistence after the final
pulse. [PulseUse.lean](PulseUse.lean) proves the action on a program,
the exact schedule count and the size of every set of indistinguishable
memories. Playback is timed from the first post-writing arrival at the
tap. Every initial wait before that arrival has zero output because the
far wire was empty at the writing boundary.

[Raw tests](test_pulse_train.py) enumerate every schedule for depths one
and two and check the timing, repeated writes, and the effect of a shared
intervention.

```sh
sh atlas/check-pulse-train.sh
sh atlas/check-pulse-use.sh
sh atlas/check-tests.sh -p 'test_pulse_*.py'
```
