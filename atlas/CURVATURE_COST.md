# What one normal direction costs

The [curvature table](CURVATURE_TABLE.md) can represent all 2ⁿ answer
patterns on n questions using one normal direction. For n ≥ 1 fix a margin
γ > 0. Require Kᵢw = uᵢv_w − hᵢw² to be at least γ for a yes and at most
−γ for a no. Errors strictly smaller than γ in the resulting curvature
cannot reverse an answer. No bound on the pure coefficients u and v is needed.

We count each squared mixed coefficient once. The exact minima are

| Quantity | Minimum |
|---|---:|
| Total over the table | γ n (2ⁿ − 2) |
| Average over equally weighted patterns | γ n (1 − 2/2ⁿ) |
| Largest sum for a single pattern | 2γ (n − 1) |

One construction attains all three. Set every uᵢ to 1. Use v_w = γ except
on the all-no pattern, where it is −γ. Use hᵢw = √(2γ) for a no in a
pattern containing at least one yes. Set every other mixed coefficient to
zero. Each question has 2ⁿ⁻¹ − 1 charged entries. For n = 1 none are needed.

## Why unequal strengths cannot save cost

Suppose w says no to i and yes to j. Swap those two answers to get z.
The all-yes column forces every uᵢ to have the same nonzero sign. Therefore
uᵢv_w and uⱼv_z are positive, and their product equals
(uⱼv_w)(uᵢv_z) ≥ γ². Their sum is at least 2γ. Enforcing both negative
answers then costs hᵢw² + hⱼz² ≥ 4γ.

A no can pair with several yes answers. Give each such pairing weight
1/(number of yes answers in w). Swapping preserves the weight and reverses
the pairing. Summing leaves each charged no counted exactly once. Restricting
the same argument to columns with a single yes gives the peak bound.

## Interpretation

With γ = 1 and ten questions the table has 10,240 entries. It needs at
least 10,220 units of squared mixed coupling, with a peak of 18 per pattern.
If each pattern has budget B, the exact capacity in this architecture is
floor(1 + B/(2γ)) questions, provided the tangent axes are available.

The total grows with the number of entries. The construction still has
n + 2ⁿ tangent axes, and a short rule can generate all its coefficients.
Squared coupling is neither a description length nor a thermodynamic cost.
The bound addresses the designated plane family in the specified basis.
It does not bound the cost of arbitrary implementations of the same lookup.

[Lean](CurvatureCost.lean) checks the paired inequality, weighted sum, count,
attainment and peak bounds for the scalar Gauss expression. The average
and capacity statements above are arithmetic consequences. Run
`sh atlas/check-curvature-cost.sh` and `sh atlas/check-tests.sh -p 'test_curvature_cost.py'`.
