# When does a clock save memory?

A sender reads a cyclic clock and must emit a fixed finite word from a
specified start, with no warm-up. The clock advances by one modulo r
regardless of the sender. The sender knows the allowed starting phases
and sees the phase at every step. Its update and output depend on its
internal state and the current phase. There is no separate time input.

**If every starting phase must work, the minimum sender state count is
exactly the clockless minimum.** This holds for arbitrary deterministic
updates and also when reversibility is required. It applies to every
finite word over any alphabet. It concerns exact production of a word
indexed relative to the start. Allowing a delay, a cyclic shift of the
target, a synchronising reset or occasional errors changes the problem.

## Counting distinguishable histories

For a word of length N, let m be the first index j < N where a suffix
beginning at j agrees with the same length segment beginning at some
i < j. Use m = N if there is no such index. An autonomous machine must
traverse m distinct states, since revisiting one forces equal remaining
outputs. Conversely a chain of m states looping back to i realises the
word. With no repeat, cycle through the whole word. For reversible
machines use the same criterion with i = 0, since the common past can
be cancelled. A cycle of length m suffices.

Now run the sender from each starting phase. At a given time the r joint
states are distinct because the phases remain distinct. At two different
times below m, even runs from different origins cannot share a joint
state. That would force the forbidden suffix agreement. In the reversible
case cancel the earlier time first, then compare two runs starting at
possibly different phases. Thus m r distinct joint states are needed.
With M sender states only M r exist, so M ≥ m. Ignoring the clock
achieves equality.

## Partial synchronisation

Keep the [four-phase readout](PHASE_PORT.md) and 512 transitions.
The sender must produce pulses at positive powers of two relative to
the start. Let s be the number of possible initial phases. The receiver
phase is allowed to differ between runs. The required pulse word stays
fixed, so the raw receiver triples need not be identical between runs.

| Possible origins | Deterministic sender states | Reversible sender states |
|---:|---:|---:|
| 1 | 66 | 128 |
| 2 | 130 | 256 |
| 3 | 194 | 384 |
| 4 | 258 | 511 |

For reversible replay, the joint state count is at least 511s by the
prefix argument. Round up after dividing by four. For s < 4 the bound
is attained by cycling the 512 positions for each allowed start.
For each current phase number its occurrences across the cycles in
increasing time order, assigning a sender slot to each. There are 128s
per phase. Each allowed initial phase uses slot zero. Every joint state
has a unique successor and predecessor. For s = 4 use the independent
511-cycle.

For ordinary replay keep 257 positions per origin, times 0 through 256.
All are distinct across times and origins. Four more joint states are
needed for one run at times 257 through 260. These have distinct phases
and no earlier position can match their remaining outputs. For a shift
below 256 the pulse at 256 would recur in silence. For larger shifts
use the pulse at 8, since the earlier index is at most 4. Hence
4M ≥ 257s + 4, giving M ≥ 64s + 2. For attainment, number the first
257 positions by phase as above. Each phase needs at most 64s + 1
slots. Add a common silent sink slot through which the clock continues
to advance.

## Evidence

[Lean](ClockOrigin.lean) checks the joint counting bounds for both
general word criteria and both pulse cases. The matching realisations
are given above. The result isolates a resource in this model. The
usefulness of a shared clock depends on how well its phase is related
to the start of the task. No cost of establishing that relation is assumed.

[Tests](test_clock_origin.py) check both constructions for all 15
nonempty origin sets. They also enumerate all one- and two-state
senders with binary outputs and one, two or three phases, comparing
the attainable length-eight words under both update rules.
Run atlas/check-clock-origin.sh and python3 -B atlas/test_clock_origin.py.
