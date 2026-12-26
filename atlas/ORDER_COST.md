# When the order of interactions saves memory

A 420-tick clock sends two consecutive high ticks per lap, starting at phase zero or one. The rest are silent. A reversible writer applies one fixed permutation U for silence and another V for high. A reader sees phase and writer state before each tick, with no schedule information. The goal is to distinguish all 1,680 ages in four laps under every sequence of early and late starts.

| Writer | Minimum states |
|---|---:|
| U and V commute | 8 |
| No commutation requirement | 6 |

Both fit in three binary bits. The advantage is in distinct states. The six-state rule is entirely classical.

## What order changes

The [six-state writer](BURST_PACKING.md) starts at 1. Silence fixes 0 and rotates 1 through 5. A high tick exchanges 0 with 1, 2 with 3, and 4 with 5. Starting at 0, silence then high gives 1 while high then silence gives 2. Yet a complete double pulse is the identity. At the end of each burst window the possible schedules have rejoined. This combination allows the writer to distinguish laps while sometimes merging alternative pulse placements even inside a burst window.

For commuting updates there is a stronger restriction. Suppose U raised to the period p is the identity. A width-w burst starts at an offset from 0 through h, with h < w and h+w ≤ p. At least two laps must be distinguished. Define R as a high tick followed by an inverse silent tick. At phase h on lap i, the possible states are

    U^h R^(wi+b) s,   b = 0,…,h,

where s is the prepared state and b counts high ticks already received. If the R-cycle had length r ≤ h, taking b = w mod r on lap zero would give the same state as b = 0 on lap one. Therefore all h+1 positions are different within a lap. Decoding requires disjoint sets across laps. For m laps this costs at least m(h+1) states. At the shortest width w = h+1 the [modular counter](JITTER_WIDTH.md) attains it.

For p = 420 every silent permutation on at most seven states satisfies the period assumption. The [strict general bound](BURST_PACKING.md) excludes five states without imposing commutation. The six-state construction works unchanged because 420−60 is a multiple of its five-tick silent cycle. The period matters. At p = 60 a seven-state independent cycle can distinguish four laps with U = V.

## Verification

[Lean](OrderCost.lean) checks the general commuting bound, the two lower bounds for 420 and both constructions. Run `atlas/check-order-cost.sh`. The [tests](test_order_cost.py) enumerate commuting pairs through five states at p = 60, test the two 420-tick designs across all offsets, and check the seven-cycle exception. Run `python3 -B atlas/test_order_cost.py`.

[Two overlapping rotations](OVERLAP_CLOCK.md) extend the comparison to arbitrarily many timing offsets and save a full binary bit.
