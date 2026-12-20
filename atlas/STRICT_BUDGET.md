# When 900 directions fall short

In the [weighted model](CONTEXT_ENERGY.md), 1000 binary questions at margin
γ = 1, weight w = 1 and separation parameter δ = 2 have unrestricted
optimum J★ = 999750. Allow another 225 and the minimum is exactly 901
normal directions. The grouped construction spends 999975. Every
900-direction solution costs strictly more.

## General result

Assume n ≥ 4, γ > 0, w ≥ 0 and L = γ + w/2 ≤ δ ≤ 2γ. The readout is
linear and nonexpanding. Every binary word must meet the margin, though
only the n words with a single no contribute to the weighted cost.

For any integer k from 1 to n, the least dimension under budget
J★ + kL² is n − k + 1.

The [rank argument](DIMENSION_GAP.md) charges at least (n − d)L² for
d < n. Equality would force every direct yes score on single-no words
to equal γ, since any overshoot contributes extra positive cost.

Write tᵢ for the direct score on the lone no in word i. The question
vectors with tᵢ < γ are linearly independent. To see why, orient a
putative nonzero relation so its coefficients sum to S ≥ 0. Testing
against each corresponding word gives zᵢ(γ − tᵢ) = γS. All coefficients
are nonnegative, impossible when tested against the all-yes word where
every direct score is positive. One more vector with tᵢ = γ can also
be included, since its equation forces S = 0 and then all coefficients
vanish.

Thus either fewer than d scores lie below γ, or exactly d do and every
remaining score exceeds γ. In both cases the squared diagonal error
relative to −w/2 strictly exceeds (n − d)L². This rules out d ≤ n − k.
The grouped construction achieves the budget at d = n − k + 1.

This leaves costs between the stated thresholds open, including the
precise minimum cost at d = 900. The cost measures squared context lengths
and weighted squared mixed derivatives. It has no assumed physical units.

[Lean proof](StrictBudget.lean) · [Arithmetic checks](test_strict_budget.py)

Run `sh atlas/check-strict-budget.sh` and
`sh atlas/check-tests.sh -p test_strict_budget.py`. The tests compare
the two formulas on 957 small cases and the 1000-question example.
