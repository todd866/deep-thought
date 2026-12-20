# A sharp noise threshold for recovering ranks

Use the [threshold detector](LAG_SPECTRUM.md) at 0, d, 2d, …, Nd with d positive. Magnitudes can now lie anywhere in [0,Nd]. Each reading sums the excesses above that threshold, with arbitrary additive error of magnitude at most ε. Accumulation is exact and the input count is known.

**If ε < d/4, every ranked magnitude can be recovered within d.** This holds for any finite population. The factor 1/4 is sharp for this guarantee over populations and grids with at least three intervals.

## Decoder

To read the (k+1)st largest magnitude x, start at zero. Advance one interval when the measured drop across it is at least (k+½)d. Stop at the first smaller drop or the last grid point. Return the threshold reached.

An interval wholly below x gets a drop of at least (k+1)d from the k+1 largest entries. An interval wholly above x gets at most kd. Two errors can change the drop by at most 2ε. Under the strict bound the only ambiguous interval is the one containing x. Ties are allowed.

## Why the strict inequality matters

At spacing 8 and error 2, these histories of seven magnitudes admit identical reports.

| Magnitudes | Median | Sum above 0 | Excess above 8 | Excess above 16 | At 24 and above |
|---|---:|---:|---:|---:|---:|
| 21,21,21,21,0,0,0 | 21 | 84 | 52 | 20 | 0 |
| 24,24,24,3,3,3,3 | 3 | 84 | 48 | 24 | 0 |
| Shared report | | 84 | 50 | 22 | 0 |

Any median estimate misses at least one case by 9 or more. Rescaling all quantities by d/8 gives the same obstruction at any spacing. The example concerns bounded errors that can conspire across thresholds.

## Even perfect readings leave ambiguity

Set b = d/(n+1). Compare n+1 copies of 2d−b and n zeros with n copies of 2d and n+1 copies of b. Their readings agree at every grid point. Their medians differ by 2(d−b), forcing worst-case error at least d−b. As n grows this approaches d. This is a uniform limit over population sizes, without claiming optimality for each fixed size.

[Lean](LagGrid.lean) checks the decoder, equal readings and decoder obstruction for the two lists, and the numerical boundary example. The median positions follow by counting repetitions. Run `sh atlas/check-lag-grid.sh` and `python3 -B -m unittest atlas.test_lag_grid atlas.test_lag_spectrum atlas.test_lag_band`.
