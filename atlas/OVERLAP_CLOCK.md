# Two overlapping rotations save a bit

Consider two laps of a clock with period p. Each lap has a burst of w consecutive high ticks. Its start can be any offset from zero through w−1, independently in each lap. The writer applies one of two permutations at each tick. A reader must identify the lap from the phase and current memory state alone. The initial state is fixed. All readings precede the tick.

For every w ≥ 4 take p divisible by each integer from 1 through 2w−1. A commuting writer needs exactly 2w states. An order-sensitive writer with **w states** suffices. This saves one binary bit for every such width, since doubling an integer increases its ceiling base-two logarithm by one. We have no general lower bound of w for the unrestricted writer.

| Burst width | Possible offsets | Example period | Minimum commuting | Order-sensitive construction |
|---|---|---:|---:|---:|
| 4 | 0–3 | 420 | 8 | 4 |
| 5 | 0–4 | 2,520 | 10 | 5 |
| 6 | 0–5 | 27,720 | 12 | 6 |

The period restriction ensures that every smaller candidate's silent permutation returns to the identity. Without that restriction an independent oscillator may help. Both designs are given the same clock. We count only the writer's states.

## Two rotations on the same memory

Start at 0. Silence cycles states 0 through w−2, fixing w−1. Signal cycles all w states. Both are reversible. A complete burst of w high ticks acts as the identity. The first lap therefore ends at w−2 irrespective of offset, since p is divisible by w−1. The construction itself needs only this divisibility and enough room for the latest burst.

At phase w, the two sets of possible readings are

| Lap | Possible states |
|---|---|
| First | 0, 1 |
| Second | w−2, w−1 |

These sets are disjoint exactly when w ≥ 4. To see why this single comparison suffices, consider an earlier reading. A burst that has yet to start can be moved to start now without affecting the reading. Continuing both candidate histories with high ticks up to phase w would preserve any collision. For a later reading before phase 2w, a completed burst can be moved to end now without changing the state, because the full burst is the identity. Undoing high ticks to phase w then preserves any collision. Once both bursts have finished, a shared permutation acts on distinct starts.

## The cost of commuting

At phase w−1 a commuting writer must distinguish all w offsets within each lap, even though the decoder asks for only the lap. This follows from the [order bound](ORDER_COST.md). A dial of size 2w incremented on high ticks attains that bound by the [width theorem](JITTER_WIDTH.md). The overlapping rotations can merge alternatives without mixing the two laps. The difference concerns classical order dependence, with no assumption of quantum dynamics or physical energy savings.

## Checks

Run `atlas/check-overlap-clock.sh` for the [Lean argument](OverlapClock.lean) and `python3 -B atlas/test_overlap_clock.py` for the [simulation](test_overlap_clock.py). The tests check the construction at periods 3(w−1) for widths 4 through 64. At w = 4, p = 420 they additionally exclude all pairs of permutations on one to three states. Setting the initial state to 0 loses no generality by relabelling. The general commuting upper bound comes from the earlier modular detector.

[Exact square-root memory](ROOT_CLOCK.md) gives the unrestricted optimum for an infinite family of widths and a general lower bound.
