# How much of a hidden population can a finite threshold grid resolve?

Suppose a known number of magnitudes lies in [0, Nd]. A detector at each threshold t = 0, d, …, Nd reports the sum of the excesses max(x−t,0), with absolute error at most ε per reported sum. Here d > 0, N ≥ 1 and ε ≥ 0. Internal accumulation is exact. Errors can be adversarial. [The pulse model](LAG_SPECTRUM.md) produces these sums directly.

The smallest absolute error that a deterministic decoder can guarantee for every ranked magnitude, uniformly over all finite population sizes, is

    R = (d/2) min(N, 2 + floor(4ε/d)).

This is a worst-case guarantee over population sizes. The decoder may know the size. A single population need not attain the supremum. The result concerns sums, so changing to averages at fixed absolute noise changes the problem.

For 11 detectors at thresholds 0 through 10, error below 0.25 permits rank recovery within 1. At 0.25 the guarantee becomes 1.5. At 0.50 it becomes 2. At 2 or above, returning the range midpoint already achieves the best uniform guarantee of 5.

## Decoder

Write m = floor(4ε/d), equivalently md ≤ 4ε < (m+1)d. If N ≤ m+2 return Nd/2. Otherwise compare readings across a window of width w = (m+1)d and slide the window by one spacing per step.

For the (k+1)st largest magnitude x, stop at the first left endpoint a where the observed drop is less than (k+½)w. Return a+(w−d)/2. If every window passes, use a one step beyond the last left endpoint. Each window wholly below x has true drop at least (k+1)w. Above x it has drop at most kw. Two readout errors cannot reverse either comparison because 2ε < w/2. Thus a−d ≤ x ≤ a+w at termination. The estimate bisects this interval.

## Why no decoder can do better

Let L = 2R. Choose n large and b = L/(2(n+1)) ≤ d. Consider two populations with 2n+1 members.

| Population | Larger values | Smaller values | Median |
|---|---|---|---|
| A | n+1 copies of L−b | n zeros | L−b |
| B | n copies of L | n+1 copies of b | b |

The sums agree at zero and at every threshold from L onward. At each interior grid point t their difference is L/2−t, with magnitude at most 2ε. Reporting the midpoint of the two readings therefore conceals the population identity at every threshold. The median error must reach at least L/2−b for one of them. Increasing n makes b arbitrarily small. This also covers a single interval, where there are no interior points.

[Lean proofs](LagStairs.lean) use the two inequalities defining m. The upper theorem checks the decoder on the finite grid. The lower theorem gives explicit lists and a common observation for any proposed smaller radius, even allowing queries at all nonnegative grid multiples. Their median positions follow by counting repetitions. The [integer tests](test_lag_stairs.py) exercise the floor rule, endpoints and saturation.

Run `sh atlas/check-lag-stairs.sh` and `python3 -B -m unittest atlas.test_lag_stairs atlas.test_lag_grid atlas.test_lag_spectrum atlas.test_lag_band`.
