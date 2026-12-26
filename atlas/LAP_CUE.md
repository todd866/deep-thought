# Seven labels can beat 88,200 counter readings

Consider the [two-lap detector](ROOT_CLOCK.md) with four possible pulse starts, a four-tick pulse, and a lap of 420² = 176,400 ticks. The writer has four states. The reader must identify the lap at every tick before the update, for independently chosen pulse starts. Only the reader gets the cue.

| Cue available at phase t | Outcome |
|---|---|
| Full phase t | Four states suffice and are optimal |
| t modulo 88,200 | Every four-state writer fails |
| t modulo 4 for t < 8, then 4 + ((t−4) modulo 3) | Four states suffice |
| No cue | Exactly 176,404 states by the [no-cue theorem](NO_CUE.md) |

The seven-label cue needs to know where the pulse window ends and where each lap begins. Its sequence has a long period even though its alphabet is small. The table counts writer memory and leaves the cost of producing that cue open. Neither seven labels nor the cue generator is claimed optimal.

## What forces the period

Let U denote silence, V pulse, x the initial state. Start the first pulse immediately and the second as late as possible. From phase w of the first lap through phase w−1 of the next, the writer visits p consecutive points on the U orbit of V^w x. Let r be its cycle length and d a dividing period of the reader's counter. If L = lcm(d,r) < p, two points L ticks apart straddle the boundary and present identical readings. Thus

    p ≤ lcm(d,r) ≤ d × writer state count.

For p = m² with all possible r dividing m, the lcm divides p and must equal p. Consequently m² divides dm, so m divides d, hence r divides d. This forces d = p. In the example every possible r from 1 to 4 divides 420. Even a counter that repeats just twice fails.

## How to retain less

For the square-root family let q = 2k+1, w = k(q+1). Throughout the first 2w ticks, the [sliding argument](OverlapClock.lean) puts every state on a rotation of its lap's phase-w set. The rotation depends only on t modulo q+1. Thereafter all pulses have completed and silence advances on a q-cycle. Separate the two regimes with disjoint labels. This uses 2q+1 labels independently of lap length. Full phase already supplies a lower bound on writer size, so the optimum carries over.

## No cue at all

Gemini proposed the following construction and lower bound for p > 4w. The [Lean proof](NoCue.lean) now establishes the exact minimum min(p+w, 2(p−w)) throughout p ≥ 2w. The [general argument](NO_CUE.md) explains how shorter laps allow state reuse.

Use states 0 through p+w−1. Silence cycles the first p and fixes the rest. Pulse fixes the first p−w and cycles the last 2w. Start at zero. The first pulse freezes the writer for w ticks, so the first lap stays below p−w and ends at p−w. A second pulse at offset b takes p−w+b to p+b, where silence fixes it. All second-lap readings are at least p−w.

For necessity, take the same early and late starts as above. The silence orbit C has at least p states by the period bound with d = 1. Its first p−w readings are in lap one. Across second offsets b the w distinct pre-pulse states give w distinct post-pulse states by injectivity of V^w. If all lie outside C, we have p+w states. Otherwise one lies in C and is followed through at least p−2w+1 consecutive second-lap readings there. These are distinct since the orbit length is at least p, and disjoint from the first-lap readings. Thus C alone has at least 2p−3w+1 > p+w states.

Run [the Lean check](check-lap-cue.sh) for [the periodic obstruction and switched cue](LapCue.lean) and `python3 -B -m unittest atlas.test_lap_cue` for [the simulations](test_lap_cue.py).
