# A first measurement can tell the observer where to look next

Three sites may hold one positive unit pulse, or all may be silent.
The only required answer is presence or absence. Take two scalar linear
measurements with squared weights summing to at most one per measurement.
Each reply has arbitrary absolute error at most ε. Site names may follow
known drift. This is a three-site variant of [pulse search](MOMENT_SEARCH.md)
with known polarity. All three comparisons below use this same task.

| Two readings | Guaranteed detection exactly when |
| --- | --- |
| Fixed weights, either sign | 8ε² < 1 |
| Adaptive, nonnegative first weights, unrestricted second weights | 8ε² < 1 |
| Adaptive, either sign | 6ε² < 1 |

The noise threshold rises by a factor of √(8/6), about 15.5%. Equality
fails in each case because the noise intervals include their endpoints.

## At 40% error

Use first weights (0.81, 0.405, −0.405). Their squared sum is 0.98415.
A first reading outside [−0.4, 0.4] certifies presence. Inside that
interval site one is excluded. If the reply is nonnegative, probe site
two alone. Otherwise probe site three alone. Report presence if this
second reading exceeds 0.4. A unit pulse there gives at least 0.6.

The sign of a first reply as small as 0.005 can guide the second probe
even though silence could have produced that reply. No fixed pair of
measurements achieves the same guarantee.

## Why the bounds are tight

For a fixed pair each site needs a coefficient of magnitude greater than
2ε at least once, or the midpoint transcript can also mean silence.
One reading must cover two sites, costing more than 8ε². Equal weights
on two sites and a separate measurement of the third attain the bound.
With nonnegative first weights, the silence reply +ε is compatible with
every site still ambiguous at any first reply. Freezing the second probe
at that branch therefore works.

For unrestricted feedback, suppose 6ε² ≥ 1. A second probe can then
cover at most one site. Any two first weights whose squares sum to at
most 2ε² admit their midpoint as a first reply compatible with either
site and silence. Hence every pair costs more than 2ε². The total budget
now forces every individual magnitude to be at most 2ε. Two of the three
weights have the same weak sign and share the silence reply +ε or −ε,
a contradiction. Conversely use (2r,r,−r) for ε < r < 1/√6.

[ProbeGain.lean](ProbeGain.lean) checks the thresholds and the
40% separation. Detection means the silence and pulse transcript sets
are disjoint. Run `sh atlas/check-probe-gain.sh` for the axiom audit.
