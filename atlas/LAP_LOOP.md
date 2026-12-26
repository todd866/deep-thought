# How much memory does a clock need to keep running?

A reversible writer must report the lap number modulo L forever, for L ≥ 2. Each lap has p ticks and one pulse of width w ≥ 1. Its start can be any of the first w offsets independently every lap. A fixed permutation U updates memory on silence and V on signal. A fixed reader sees memory alone before each tick. There is no reset, external phase reading or known final lap.

The exact minimum number of writer states is

| Timing condition | States | One optimal rule |
|---|---:|---|
| Pulses can touch, p = 2w−1 | Lp | Count every tick |
| At least one silent tick separates pulses, p ≥ 2w | L(p−w) | Count only silence |

For example, a clock with 24 labels and w = 30 needs 1,416 states at p = 59 and 720 at p = 60. Both inputs permit thirty different pulse offsets. The extra tick in the second design guarantees that every lap ends in silence.

## Why counting silence works

A lap with a guaranteed gap contains exactly p−w silent ticks. Its last tick is necessarily silent. On a ring of L(p−w) states, let each silent tick advance one position and let a pulse tick leave the position unchanged. Reading the block number by integer division gives the lap modulo L. All histories arrive at the same next block boundary.

For necessity take the earliest pulse in each lap. After the pulse, the writer crosses p−w positions under U. A repeat before the lap ends would bring the next boundary state back early, giving it two incompatible labels. Since the reader must distinguish all L labels, each needs its own p−w states. This argument allows arbitrarily many possible internal states at each boundary.

When pulses can touch, every lap can play the role of the first lap in the [touching-pulse argument](TOUCH_CLOCK.md). The w possible starts and the next w−1 states of the latest pulse must all differ. This costs p states per label. Advancing on every tick attains the bound.

## The cost of needing another boundary

For p = 100, w = 10 and two labels, the [finite detector](NO_CUE.md) needs 110 states. It may stop tracking time after the second pulse. A clock alternating those two labels indefinitely needs 180. The extra 70 states buy the ability to recognise another boundary. At p = 2w both designs need the same number of states.

This is a statement about finite reversible memory and an externally specified sequence of updates. It assumes a pulse duration and a lap length. No energy law, spatial dimension or origin of ticks is inferred.

## Checks

[Lean](LapLoop.lean) uses an invariant set of permitted starts at each natural-number lap. The initial set is inhabited and the step law propagates every permitted offset. The reader is fixed across histories. The lap index appears in the specification only. The writer receives a single binary input. Run [the checker](check-lap-loop.sh) and `python3 -B -m unittest atlas.test_lap_loop`. The [tests](test_lap_loop.py) enumerate reachable states through a complete label cycle and check return to the initial state.

[Hidden motion and persistent memory](LAP_RIGIDITY.md) characterises what optimal clocks can retain and the exact cost of additional boundary states.
