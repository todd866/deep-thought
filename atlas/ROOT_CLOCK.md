# Exact square-root memory for two laps

How much memory does a reversible detector need to tell whether the same clock phase belongs to the first or second lap? In the [overlap model](OVERLAP_CLOCK.md) the answer can grow as the square root of the timing uncertainty.

On each lap of p ticks, a pulse lasts w ticks and starts at an independently chosen offset in 0 through w−1. The writer applies fixed permutations U for silence and V for pulse, starting from a known state. The reader sees the phase and memory before each update. Assume p is divisible by all integers from 1 through 2w−1. This removes small autonomous clocks as a shortcut. We count writer states only. The external phase and potentially enormous lap duration are free in this model.

For every positive integer k set w = k(2k+2). The exact minimum is **2k+2 states**, or 1 + √(1+2w). With commuting updates the [known minimum](ORDER_COST.md) is 2w. The ratio is exactly 2k.

| Possible starts | Commuting | Unrestricted | Fixed-width bits |
|---:|---:|---:|---:|
| 4 | 8 | 4 | 3 → 2 |
| 12 | 24 | 6 | 5 → 3 |
| 60 | 120 | 12 | 7 → 4 |
| 220 | 440 | 22 | 9 → 5 |
| 20,200 | 40,400 | 202 | 16 → 8 |

## Why fewer states fail

Start the first pulse as late as possible. Call the state at its end y. Let L be a common multiple of the lengths of the two permutation cycles through y. If w ≤ L < 2w, start the second pulse at b = 2w−1−L. By then the writer has taken p−L silent steps since y and so is back at y. At phase w the second lap reads V^(w−b)y. This equals the first lap reading, since the first lap had one pulse tick by phase w and the difference in pulse counts is exactly L.

Any positive common period below 2w has a multiple in that window. For N ≥ 2 states, equal cycle lengths give a common period at most N, and unequal lengths give one at most N(N−1) by multiplication. One state fails immediately. Thus **N(N−1) ≥ 2w** for every width. For the claimed family, even 2k+1 states fall short.

## How the optimum works

Set q = 2k+1. Silence cycles the first q states and fixes the last. Pulse cycles all q+1 states. A full pulse is an identity. Starting at zero, the first lap finishes at −w modulo q, which is k+1.

At phase w, starting from d in {0,k+1} with offset a, the state is

    d + floor((a+d)/q).

Each wrap of the shorter silent cycle contributes one extra step relative to the longer pulse cycle. The floor lies between zero and k. So the entire first lap at this phase occupies the lower half and the second occupies the upper half. The [sliding argument](OverlapClock.lean) transports separation to every phase. The writer can forget the exact arrival time while retaining the lap.

[Lean](RootClock.lean) proves the construction under q dividing p and enough room for the pulse, the general collision bound under closure of silent cycles, and the final arithmetic comparison. [Tests](test_root_clock.py) simulate all offsets and phases for k from 1 through 12 on shorter compatible clocks and check the full period arithmetic through k = 50. This is a classical result about memory and temporal order. It gives no spatial dimension or energy cost.

## Reproduction

Run `atlas/check-root-clock.sh` and `python3 -B -m unittest atlas.test_root_clock` from the repository root. The Lean lemmas `readout` and `late_floor` use different names for the first-lap offset in the comparison. Once the initial state is fixed, comparing every first-lap offset with every second-lap offset suffices because the first lap ends in the same state for every offset. The lower bound needs only the latest first offset.

[Phase cues](LAP_CUE.md) shows when a small set of labels preserves the optimum and why a much larger repeating counter can fail.
