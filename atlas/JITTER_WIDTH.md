# When one tick of uncertainty defeats synchronisation

A [precisely timed wrap pulse](BLIND_WRITER.md) lets a two-state memory count two laps of a 60-phase clock. Let the pulse start either at phase zero or one, chosen separately on each lap. The reader sees the clock phase and memory, but cannot see the pulse schedule. The writer sees only the binary input. Both silence and signal apply fixed permutations of its memory.

**A one-tick pulse now fails for every writer of up to six states. A two-tick burst needs exactly three states.** The reader can distinguish all 120 ages even across different allowed schedules.

## The missed lap

Read before each update. Start the first pulse at zero and the second at one. After the tick at zero the writer sees 60 consecutive silent updates. Every possible cycle of the silent permutation divides 60. At ages 1 and 61 the writer and clock therefore agree. Even a decoder told this particular schedule could not separate those two snapshots.

In general a burst of width w starts at an offset from 0 through h within a period p. Assume h+w ≤ p. If w ≤ h, use offsets zero and w. Between the readings at ages w and p+w there are p silent transitions. The collision follows whenever all possible silent cycle lengths divide p. Taking p = B! gives this obstruction for any budget of B states, provided the burst fits. Outside this divisibility assumption an independent clock can sometimes disambiguate the laps.

## A sharp width threshold with enough states

If w > h, leave the memory unchanged during silence and add one modulo wm on each high tick. For m laps this needs wm states. At phase t of lap j, offset a gives the count

    wj + min(w, max(0, t−a))   modulo wm.

At a fixed phase the possible partial counts span at most h. Subtract the common minimum partial count modulo wm. Each lap now occupies a disjoint interval starting at wj and ending no later than wj+h. Earlier offsets have no effect, since each complete lap contributes exactly w. This works for every period in which the burst fits.

Thus for m ≥ 2, periods divisible by every integer through B, and B ≥ (h+1)m, the shortest sufficient contiguous burst under that budget has width h+1, assuming it fits. The construction gives a sufficient memory size. The width theorem does not optimise memory for wider bursts. No dropped pulses, variable widths, feedback, additional phase signals to the writer or external timing traces are allowed.

## Three states are optimal in the 60-phase example

Let silence advance a trit by one modulo three, and let each high tick negate it. Two adjacent negations cancel. Over a lap, 58 advances therefore move the trit by one, independent of the burst placement. The first lap starts at 0 and the second at 1.

| Phase | Possible first-lap states | Possible second-lap states |
|---|---|---|
| 0 | 0 | 1 |
| 1 | 0, 1 | 2 |
| 2 | 0, 2 | 1 |
| 3 through 59 | (phase − 2) mod 3 | (phase − 1) mod 3 |

The sets are disjoint at every phase. With two states or fewer, every permutation squared is the identity. An early double pulse followed by 58 silent ticks therefore restores the starting state. The two laps cannot be distinguished. This proves optimality for this example. Silence acts as an input here.

## Verification

[Lean](JitterWidth.lean) proves the obstruction for arbitrary fixed permutations, the lap recurrence, and exact decoding across arbitrary schedules for the counter. Run `atlas/check-jitter-width.sh`. The [simulation](test_jitter_width.py) enumerates independent offsets for 60 combinations of widths, jitter bounds and lap counts and checks the 60-phase example. Run `python3 -B atlas/test_jitter_width.py`.

The tests also enumerate all silence and pulse permutation pairs on one through four states for periods 12 and 60. Four of 36 three-state pairs handle the two-tick burst for each period. Lean checks the displayed three-state construction and the obstruction on two states.

[Several uncertain laps](BURST_PACKING.md) gives a strict lower bound on memory and a six-state detector for four laps.
