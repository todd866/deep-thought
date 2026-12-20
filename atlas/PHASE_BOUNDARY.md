# A continuous signal and a discontinuous storage budget

In the [shared drift model](PHASE_SPACING.md), take m switches reporting
zero and m reporting a common positive separation a. The switches have
distinct labels even when their reports coincide. The individual jitter
limit is d = 17/400. At the critical separation a = 2d, the number of
possible switch patterns is 2^(m+1) − 1. Move the second group inward by
any δ with 0 < δ ≤ 2d and every one of the 2^(2m) patterns becomes possible.

| Separation | Minimum extra bits for exact input recovery |
| --- | --- |
| 17/200 | m + 1 |
| 17/200 − δ | 2m |

For 1,000 labelled switches, that is a jump from 501 to 1,000 bits.
At equality a zero in the switch comparison takes the positive branch.
The first group can vary while the second is all positive, or the second
can vary while the first is all negative. Those sets overlap in one
pattern. Below threshold, a common drift midway between the groups
lets every switch vary. In the strict distance graph, all m² edges
between groups appear at once.

[PhaseBoundary.lean](PhaseBoundary.lean) proves the counts, exact budgets
and a bound of 2tδ on the change in the real normalised bispectrum at
t = 100π/3. Any fixed positive readout tolerance therefore allows
overlapping measurements for arbitrarily large budget gaps. This example
uses a hard decision boundary and repeated reports. It establishes a
discontinuity of worst-case exact recovery in this model.

## Where the one-bit selector survives

[PhaseTolerance.lean](PhaseTolerance.lean) proves that for any two
nonempty lists of the same length, the real normalised bispectrum at t
changes by at most 4t times the mean absolute coordinate displacement.
Expand it as the average of cos(t(yᵢ + yⱼ − 2yₖ)) over all ordered triples.
The three coefficients have absolute values summing to four.

For either [seven-cluster family](PHASE_BIT.md), compare the sorted
perturbed reports with the sorted originals. The same fixed phase bit
selects the exact budget of the perturbed reports whenever both hold.

* Each displacement is at most 1/800. This preserves the strict distance graph.
* Absolute scalar readout error plus 4t times mean absolute displacement
  is strictly below 1/98. This preserves the decision.

The perturbed families need no assumption of identical power spectra.
The first condition protects the answer and the second protects the
measurement. These are sufficient bounds. They need not be sharp.

Run `sh atlas/check-phase-tolerance.sh`, `sh atlas/check-phase-boundary.sh`
and `sh atlas/check-tests.sh` from the repository root.
