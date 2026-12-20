# When a ring hides continuous drift

The [binary ring](RING_RECORD.md) matches all pairwise comparisons in normalised minimum separation. What changes when neighbouring oscillators can differ by any real phase offset?

Use N ≥ 3 vertices and lifted real phases x. The spread D is the largest pairwise absolute difference. Each edge measures a difference and contributes its square times a fixed weight. Weights are nonnegative and sum to one. For equal weights the score is the mean squared difference per edge. A larger minimum score at fixed spread makes large drifts harder to hide. This compares measurement geometry. It does not model coupling dynamics, measurement noise or energetic costs.

| Layout | Comparisons | Minimum score at D = 1 | N = 9 |
|---|---:|---:|---:|
| Ring | N | 1 / (⌊N/2⌋ ⌈N/2⌉) | 1/20 |
| Star | N−1 | 1 / (2(N−1)) | 1/16 |
| Complete | N(N−1)/2 | 1 / (N−1) | 1/8 |

Multiply by D² for another spread. At nine vertices the star has 25% more worst-case squared signal than the ring. The complete layout gives 2.5 times the ring score. These ratios are for squared readings.

## Where the difference goes

**Ring.** Orient both arcs from the minimum to the maximum. Along an arc of a edges the increments sum to D, so their squared sum is at least D²/a. With complementary arc length b, dividing the two contributions by a+b gives D²/(ab). Taking the endpoints as far apart as possible maximises ab. Linear ramps on both arcs attain equality. For nine vertices, one such sequence around the ring is 0, 1/4, 1/2, 3/4, 1, 4/5, 3/5, 2/5, 1/5.

**Star.** The two extreme vertices alone contribute at least D²/2 in squared deviations from the centre. Choose two leaves as the extremes and put every other vertex halfway between them. This achieves equality. The star ties the ring at seven vertices and wins for every N ≥ 8.

**Complete.** The ordered sum of squared differences is twice N times the sum of squared deviations from the mean. Again the two extremes force at least D²/2 in deviations. The midpoint configuration attains equality. Dividing by N(N−1) gives the stated mean.

## Why no fixed weighting does better

Choose a uniformly random pair of distinct vertices as the extremes and put all others at the midpoint. For each edge the chance of connecting both extremes is 2/(N(N−1)). The chance of touching exactly one is 4(N−2)/(N(N−1)). Its expected squared difference is therefore D²/(N−1). With total weight one the whole network has the same expectation. At least one placement scores no higher. This proves the complete design is optimal, without claiming uniqueness.

The phases here share an unwrapped real coordinate. Using shortest circular distances or allowing nonzero winding changes the question. The score also differs from decoding discrete records. Intermediate phase levels allow a ramp that binary signs cannot realise.

[Lean](ContinuousRing.lean) checks the two-arc inequalities and linear ramps, the balanced split, the star and complete bounds and witnesses, the crossover and the weighted averaging argument. It represents the cycle by its two arcs and uses ordered pairs for the dense sum. The formal probes use endpoints ±1, so their spread is two. [Exact tests](test_continuous_ring.py) use unit spread. Run sh atlas/check-continuous-ring.sh and python3 -B -m unittest atlas.test_continuous_ring.
