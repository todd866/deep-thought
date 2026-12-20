# When does a small advantage require many directions?

In the [simplex model](UNIFORM_SCALING.md), allow an absolute tolerance τ
on the total mixed cost. Keep all the answer margins exact. The budget is
n(2γ − ρδ) + τ, where 0 ≤ ρ ≤ 1, τ ≥ 0 and 0 < δ ≤ 2γ.

[Lean](Tolerance.lean) proves that the minimum dimension is exactly the
one for a reduced target fraction

    r = max(0, ρ − τ/(nδ)).

Once τ covers nρδ, the one-direction construction is feasible and optimal
for positive n and γ. This also covers δ = 0 directly without division.

The stronger result, `errorLaw`, gives D/n = r² + o(1) uniformly in the
parameters. They can all vary with n. The proof compares each effective
target with the next larger point on a fixed finite grid. Monotonicity
transfers the upper bound, while the rank inequality supplies the lower
bound. A fixed-target limit alone would not justify a changing target.

## One absolute tolerance, three outcomes

Take γ = 1, ρ = 0.9 and τ = 0.1.

| Separation parameter | Effective fraction | Limiting dimension fraction |
| --- | --- | --- |
| 1 | 0.9 − 0.1/n | 81% |
| 1/n | 0.8 | 64% |
| 1/n² | max(0, 0.9 − 0.1n) | 0%, exactly one direction for n ≥ 9 |

The tolerance is on a sum of squared mixed derivatives. It does not
describe sensor noise, running time, physical power or finite arithmetic.

Run `sh atlas/check-tolerance.sh` for the four proofs and their axioms.
Run `sh atlas/check-tests.sh -p test_tolerance.py` for the rational checks
of the thresholds and examples.
