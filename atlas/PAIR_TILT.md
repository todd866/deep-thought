# What pairwise separation adds

For the [limited separation example](TILTED_BUDGET.md), 501 directions
are impossible. Combining the rank estimate with the spread of the
question vectors raises the lower bound to 695. The subsequent [row sum proof](ROW_BUDGET.md) gives the exact answer of 801.

For every positive ρ define R = δ(ρ² + d/(n−1))/(2ρ). The mean direct
score on the single no exceeds γ − R. To see this, apply Young's
inequality to the difference of each pair of question vectors and
the corresponding difference of contexts. Sum over ordered pairs.
The total squared question spread is strictly below 2nd by
[RankSavings.budget](RankSavings.lean). Each context pair contributes
at most 2δ². Optimising ρ gives R = δ√(d/(n−1)) for d positive.

For n ≥ 4, d < n, γ and δ positive, w nonnegative and
0 < t ≤ min(2γ, γ+w/2), this improves the previous lower bound by
(2(γ−t)+w)n(δ−R) whenever R < δ.

With ρ = 5/6 and t = 3/5 the lower bound on excess in the example
is 875 − 833d/925. At d = 694 this exceeds the allowance by 23/925.

[Lean proof](PairTilt.lean) · [Exact tests](test_pair_tilt.py)

Run `sh atlas/check-pair-tilt.sh` and `sh atlas/check-tests.sh -p test_pair_tilt.py`.
