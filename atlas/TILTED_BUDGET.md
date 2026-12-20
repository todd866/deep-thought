# Inferring dimension from limited separation

Take the [weighted model](CONTEXT_ENERGY.md) with 1000 questions,
margin and weight both 1, and separation parameter δ = 1/2.
The unrestricted minimum cost is 1,000,750. Allow 250 more.
The [original rank estimate](DIMENSION_GAP.md) permits even one
direction at that budget. The new inequality requires at least **501**.
The [pairwise estimate](PAIR_TILT.md) subsequently rules out 501.

## Why the bound changes

The old proof measures squared error from the best unrestricted score
matrix. A matrix with fewer independent directions also has trouble
matching other target matrices. We can choose the most informative
one while accounting for how far we moved the target.

For n ≥ 4, γ > 0, w ≥ 0, put C = min(2γ, γ + w/2). Suppose
0 < δ ≤ C and d < n. Write E for cost above the unrestricted minimum.
For every test separation 0 < t ≤ C,

    E > (n − d)t² − n(t − δ)².

The rank penalty grows with t. Moving the target costs only a quadratic
penalty in the shift. The mean diagonal score is at least γ − δ, so
the remaining linear term has the right sign. Equality would require
all direct yes scores to hit their margins, which contradicts the
[independence argument](STRICT_BUDGET.md).

For d > 0 the best test in this family is t = min(C, nδ/d).
When the cap does not bind, this implies

    d > (nδ)² / (E + nδ²).

In the example at d = 500, the best target doubles the separation
from 1/2 to 1. The rank penalty rises from 125 to 500 while the shift
costs 250. Hence E must exceed 250. The same target excludes every
smaller dimension too. The physical model and its actual separation
constraint stay fixed throughout.

[Lean proof](TiltedBudget.lean) · [Rational arithmetic tests](test_tilted_budget.py)

Run `sh atlas/check-tilted-budget.sh` and
`sh atlas/check-tests.sh -p test_tilted_budget.py`.
