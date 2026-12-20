# What survives when some oscillators turn the other way?

A decoder knows the complete starting phases of n unit oscillators and
the magnitude d of the rotation. One bit reports a common direction.
At most m oscillators go the other way, with 2m ≤ n. The decoder knows
the bound and cannot see which oscillators disagree.

The exact least possible worst-case sum of squared future cosine errors is

    4m(n−m)/n · sin²(d).

Without the bit, both unanimous directions are possible. The
[hidden direction result](DRIFT_COST.md) gives error n sin²(d).
When this baseline is positive, the fraction of error removed by the
bit is therefore (1−2m/n)².

| Maximum dissent | Fraction of error removed |
| ---: | ---: |
| 0% | 100% |
| 5% | 81% |
| 10% | 64% |
| 25% | 25% |
| 50% | 0% |

## Optimal prediction

Let x and y be the present cosine and sine, and let a be the signed
angle reported by the bit. Predict

    x cos(a) − (1−2m/n) y sin(a).

Only the direction-dependent term shrinks. The coefficient works even
when dissent is chosen adversarially after the initial phases are known.

For the lower bound, put every initial phase at π/2. Choose any m
dissenters and consider all cyclic shifts of this set. Each coordinate
disagrees on exactly m of the n shifts. Completing the square gives a
lower bound on the average loss of any deterministic prediction.
At least one shift incurs that much loss. No distributional assumption
on actual dissent is needed.

The direction bit is supplied externally. This model does not explain
how a population forms, transmits or maintains it. The error fraction
is a prediction metric, not an information or energy measure.

[Lean proof](Dissent.lean) checked by `sh atlas/check-dissent.sh`.
Run `sh atlas/check-tests.sh -p test_dissent.py` for exact finite checks.
