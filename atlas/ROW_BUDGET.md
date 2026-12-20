# Exactly 801 directions under limited separation

With 1000 binary questions, margin γ = 1, separation parameter δ = 1/2
and weight w = 1, the unrestricted optimum is 1,000,750. At a budget
of 1,001,000 the minimum dimension is **801**. With 800 directions the
cost is at least 1,001,000.01. With 801 the grouped construction meets
the budget exactly. These are quadratic costs in the [weighted model](CONTEXT_ENERGY.md).

This closes the gap left by the [501](TILTED_BUDGET.md) and
[695](PAIR_TILT.md) lower bounds. The [901 example](STRICT_BUDGET.md)
has different separation and budget parameters.

## General theorem

For n ≥ 4, γ > 0, 0 < δ ≤ 2γ, w = 2δ and integer 1 ≤ k ≤ n−2,

    budget = unrestricted optimum + kδ(2γ+δ)
    least number of normal directions = n−k+1.

For the upper bound dedicate one direction to each of n−k questions
and share one more among the remaining k. Every binary word must meet
the margins. Only the n single-no words contribute to the objective.

## Why each saving needs room

On the word with a lone no at i, add up all direct scores minus their
common reference γ. Call this row sum bᵢ. A negative sum means that
the drop on the no outweighs every overshoot on the yes answers combined.

The questions with negative row sums are linearly independent. Otherwise
choose a nonzero relation among them with nonnegative coefficient sum.
Testing on the all-yes word forces a negative coefficient. Pick the
most negative one, at i. On word i every off-diagonal deviation is
nonnegative. The weighted sum of deviations is therefore at least
the minimum coefficient times bᵢ, strictly positive. The relation
itself makes that sum nonpositive.

Thus at most d rows can have negative sums. If d ≤ m ≤ n and m ≥ 2,
pad their index set to size m. The separation constraint implies
bᵢ + bⱼ ≥ −2δ for distinct rows. Summing inside the padded set gives
Σbᵢ ≥ −mδ over all rows.

## Why equality fails

Compare the score matrix to a target with every entry raised by e ≥ 0,
keeping the same diagonal drop δ. Combining the rank estimate with
the row sum bound gives the following lower bound on excess cost.

    (n−m)δ(2γ+δ) + 2e(n−m)δ − n²e²

For m = n−k, choose e = kδ/n². The last two terms contribute
(kδ/n)², strictly positive. In the example that extra term is 1/100.
The shift changes only the proof's reference matrix. No additional
precision requirement is imposed on the system.

This proves exact dimension thresholds at the stated budgets. The
[weighted extension](WEIGHTED_ROW.md) covers further weights and both
endpoints. The full cost curve at intermediate dimensions remains open.

[Lean proof](RowBudget.lean) · Run `sh atlas/check-row-budget.sh`.
