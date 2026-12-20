# What does one hidden direction cost?

In the [weighted model](CONTEXT_ENERGY.md), take 1,000 questions, margin
1 and separation parameter 1/2. Keep the required answers fixed and
change the weight w on the squared mixed derivatives.

| w | Unrestricted minimum | Budget | Excess allowed | Least dimension |
|---|---:|---:|---:|---:|
| 1 | 1,000,750 | 1,001,000 | 250 | 801 |
| 1/2 | 1,000,000 | 1,000,250 | 250 | 751 |
| 1/2 | 1,000,000 | 1,001,000 | 1,000 | 1 |

A system with one direction can use the same context for every word.
The question-specific mixed terms can then supply all the distinctions.
This model permits those terms to depend on the entire word. Counting
normal directions does not count the complexity of specifying the terms.
The comparison shows why output accuracy alone cannot identify that
dimension. Even a budget needs a specified cost model.

## A sharp one-direction test

For n ≥ 2, γ > 0 and w ≥ 0 the minimum with one direction is

    J₁ = n²γ² + 2nγw.

It holds for every separation allowance. In one dimension, each pair
of diagonal direct scores has product equal to the product of the two
cross scores, hence at least γ². The all-yes context fixes a common
orientation, so the diagonal scores are positive. Their pairwise sums
are at least 2γ. Summing gives a mean of at least γ, and the quadratic
cost bound gives J₁. The shared context attains it. At the original
budget, one direction is feasible exactly when w ≤ 1/2.

## A family of exact thresholds

Assume n ≥ 4, γ > 0, 0 < δ ≤ 2γ, 0 ≤ w ≤ 2δ and δ ≤ γ+w/2.
For every integer k from 1 through n, the budget

    J★ + kδ(2γ+w−δ)

requires exactly n−k+1 directions. J★ is the unrestricted minimum.
The [row sum argument](ROW_BUDGET.md) extends because the coefficient
2(γ−δ)+w is nonnegative and the remaining yes-score overshoot carries
nonnegative weight 2δ−w. The one-direction test supplies the endpoint
that the pairwise sum argument cannot cover. Arbitrary budgets between
these thresholds remain open.

[Weighted inequalities](RowBudget.lean) · [One-direction and threshold proofs](OneDirection.lean)

Run `sh atlas/check-row-budget.sh` and `sh atlas/check-one-direction.sh`.
