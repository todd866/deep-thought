# The cost of keeping the lap without a clock reading

A writer starts in a fixed state. Each tick applies one of two fixed permutations, U for silence and V for signal. Each of two laps lasts p ticks and has w consecutive signal ticks, starting independently at any offset from 0 through w−1. Before each update the reader sees only the current state and must identify the lap. All first-lap readings must therefore be disjoint from all second-lap readings, across all histories. The writer still receives ticks and a pulse train. This model removes the phase display, while retaining that external timing structure.

For positive w and p ≥ 2w, the exact minimum number of writer states is

    N = min(p + w, 2(p − w)).

For a 60-tick lap the memory requirement first rises and then falls.

| Width and number of possible starts | Minimum states |
|---:|---:|
| 1 | 61 |
| 10 | 70 |
| 20 | 80 |
| 25 | 70 |
| 30 | 60 |

Increasing w changes both uncertainty and pulse duration. The turning point at p = 3w concerns this joint change. At p = 2w−1 the latest pulse can end exactly at the boundary. The [complete theorem](TOUCH_CLOCK.md) proves that this case requires 2p states. It also verifies that the same decoder works across different first-lap histories throughout the range above.

## Why no smaller detector works

Start the first pulse immediately. Write y for the state just after it and r for the length of the silence cycle through y. The [boundary argument](LAP_CUE.md) with a constant cue gives r ≥ p. The first p−w points on this cycle belong to lap one.

Suppose r < N. Look at the first N−r possible second pulse offsets b. This many offsets exist because N ≤ p+w. Each begins at a different point of the cycle, so applying the same permutation V exactly w times gives distinct end states.

None can be on that cycle. If one landed at index i below p−w, it would already duplicate a first-lap reading. Otherwise it would return to y after r−i silent ticks, at second-lap phase

    b + w + r − i < N + w − (p − w) ≤ p.

The return would again duplicate a first-lap reading. Counting the cycle and these extra states gives at least N. Counting only the earliest N−r offsets makes the argument work for shorter laps.

## How to attain the bound

Number the states from zero. Silence cycles the first p states. Signal cycles the last N−(p−w) states. Both fix everything outside their respective cycles. Start at zero. The first pulse holds the state still and the lap ends at p−w, independently of offset. Earlier readings are strictly below that threshold.

The second pulse starts at p−w+b. For p ≥ 3w it finishes at p+b, which silence fixes. When 2w ≤ p < 3w, the signal cycle is shorter. If the pulse wraps, it finishes at w+b. The remaining p−b−w quiet updates reach zero exactly at the end of the second lap, after the last required reading. If it does not wrap, silence fixes the result. Every reading in lap two stays at or above the threshold.

Gemini proposed the long-lap construction and a counting proof for p > 4w. The shorter cycle and the offset count above extend it. Run [the Lean checker](check-no-cue.sh) for [the proof](NoCue.lean) and `python3 -B -m unittest atlas.test_lap_cue` for [the simulations](test_lap_cue.py).
