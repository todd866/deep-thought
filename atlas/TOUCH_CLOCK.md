# One guaranteed silent tick can nearly halve the memory

The reader sees only the current state of a reversible writer. It must tell the first lap from the second, including while a pulse is in progress. A lap lasts p ticks. A pulse lasts w ticks and starts at any offset from 0 to w−1, independently on each lap. The writer starts in a known state and applies one fixed permutation for silence and another for signal. Readings precede updates. Every allowed pulse fits precisely when p ≥ 2w−1.

The exact minimum for positive w is

| Lap length | Writer states required |
|---|---:|
| p = 2w−1 | 2p |
| 2w ≤ p ≤ 3w | 2(p−w) |
| p ≥ 3w | p+w |

With w = 30, a 59-tick lap needs 118 states. A 60-tick lap needs 60. Both allow exactly the same thirty pulse offsets. Lengthening each lap by one tick guarantees silence between pulses even for the latest first start and earliest second start. The state ratio is 2−1/w. This comparison changes lap length, and counts states rather than energy or number of bits.

## Why touching costs the full counter

Write U for silence, V for signal, x for the initial state, z for the latest first pulse's start and y for its end. At the boundary case y is exactly the start of lap two. A single decoder requires every possible first-lap reading to differ from every possible second-lap reading, even across different histories.

**First lap.** The w potential pulse starts U^a x are distinct. If two coincide, advance both through silence until the later one reaches z. The earlier history could then start its pulse there and reach y before the boundary. The next w−1 states along the pulse from z are also distinct, since any repeat would bring y back early. None can be another possible pulse start, since that would again let a shorter prefix of a pulse reach y on lap one. This supplies 2w−1 distinct first-lap readings.

**Second lap.** Start the first pulse immediately. Its end is followed by w−1 quiet steps to reach lap two. The next w possible pulse starts are distinct. A repeat would, by reversing silence, bring the second lap's starting state into the first lap's quiet tail. Applying V exactly w−1 times to each start preserves distinctness.

Now use the latest first pulse and an immediate second pulse. Its first w−1 readings from y are distinct by reversibility and the first-lap argument. They cannot equal any of those w advanced starts. Reversing w−1 signal steps from such an equality puts one side inside the first pulse and the other at a second-lap pulse start. Thus lap two also needs 2w−1 states. A single 2p-cycle advancing on either input attains the bound.

## Verification scope

[TouchClock.lean](TouchClock.lean) proves both bounds together in `exact_size`. The earlier [NoCue](NoCue.lean) predicate compares laps sharing the first pulse offset. This weaker condition suffices for its lower bound. The new `Decodes` quantifies the first offset independently on both sides, and `uniform` verifies the [earlier construction](NO_CUE.md) works under that stronger requirement. A decoder can simply test membership in the set of possible first-lap readings.

Run [the Lean checker](check-touch-clock.sh) and `python3 -B -m unittest atlas.test_touch_clock atlas.test_lap_cue`. [The tests](test_touch_clock.py) check both sides of the boundary through width 64 and exhaust smaller permutation pairs for touching widths one and two. Relabelling allows the starting state to be fixed at zero. The theorem assumes discrete updates and prescribed pulse timing. It places a cost on recognising a boundary without a phase display.

[Recurring clocks](LAP_LOOP.md) give the exact cost when the decoder must keep reporting the lap modulo L indefinitely.
