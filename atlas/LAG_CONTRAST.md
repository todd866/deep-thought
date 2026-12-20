# Temporal order in a single lagging variable

Consider a scalar response starting at zero. Each observation replaces
the previous value x by r x + g u, where 0 ≤ r ≤ 1 is the retained
fraction and g is input gain. Compare two five-sample records.

* Grouped signs have inputs (+1, +1, −1, −1, 0).
* Alternating signs have inputs (+1, −1, +1, −1, 0).

Give each record and its sign reversal equal weight in its own group.
Each time slice has the same distribution across groups. Every record
has the same unordered observations, mean and endpoint. Nevertheless,
for any positive gain and 0 < r < 1, the grouped record gives the
larger final response magnitude.

## Exact contrast

The grouped magnitude is g r(1−r)(1+r)². The alternating magnitude is
g r(1−r)(1+r²). Their difference is 2g r²(1−r). The final zero input
matters because it contributes one more factor of r.

| Gain convention | Retention at unique peak | Maximum difference |
| --- | ---: | ---: |
| Fixed increment, g = 1 | 2/3 | 8/27 |
| Unit steady response to constant input, g = 1−r for r < 1 | 1/2 | 1/8 |

For the second convention r = 1 gives zero gain and no response.
Both endpoints have zero contrast. The location of the peak depends
on the choice of gain and the observation schedule.

For unit gain a single threshold separates both groups strictly for all
additive errors of magnitude at most ε on the measured **final magnitudes**
exactly when ε < r²(1−r). At r = 1/2, the two readings are 9/16 and 5/16.
The midpoint 7/16 tolerates any error bound below 1/8. A threshold of
0.4 also separates the exact readings, with a smaller margin of 0.0875.

## Interpretation and verification

This is a counterexample to inferring a high-dimensional mechanism from
sensitivity to history alone. A single scalar retains enough information.
It provides no empirical estimate of biological retention or measurement
error. An ordered record can improve prediction even when each single
observation and the histogram of all observations fail.

[LagContrast.lean](LagContrast.lean) checks the matching observations,
factorisations, strict ordering, both unique maxima and the sharp
unit-gain threshold criterion. Run `sh atlas/check-lag-contrast.sh` and
`python3 -B -m unittest atlas.test_lag_contrast` for a separate recurrence
check at 301 rational retention values for each convention.
