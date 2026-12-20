# When the best readout stops using extra separation

In the [simplex model](SIMPLEX_COST.md), increasing the permitted separation
between contexts reduces the minimum mixed cost. What happens when the
vectors carrying those contexts also have a cost?

Take n ≥ 2 questions, positive margin γ, separation parameter 0 ≤ δ ≤ 2γ
and nonnegative weight w. The direct linear readout cannot increase distances.
Every binary word must meet its signed margins. For the n words with a
single no, charge

    J = Σᵢ ‖vᵢ‖² + w H,

where H sums squared mixed derivatives on those words. This includes any
shared offset in the context vectors. It still omits the question vectors
and all other contexts. This quadratic cost has no assigned physical units.

## Exact optimum and stability

Let s = max(γ − δ, −w/2). The [Lean proof](ContextEnergy.lean) gives

    min J = n [(n − 1)γ² + s² + w(γ + s)].

At equality, the direct scores are γ on every yes and s on the single no,
before the mixed correction. The excess J above the minimum bounds the
sum of squared deviations of every direct score from this pattern.
For δ > 0, every optimum needs at least n normal directions and n suffice.

The explicit optimum uses question axes and vectors whose coordinates are
the direct scores. Its separation parameter is min(δ, γ + w/2). Increasing
δ past γ + w/2 buys no further improvement. This plateau is accessible
when w < 2γ. The result concerns a different objective from the
[dimension fraction law](UNIFORM_SCALING.md).

For γ = w = 1 and δ = 2, each no can reach −1 directly, leaving no mixed
cost. That choice costs n per context. The optimum instead places the
direct score at −1/2 and subtracts another 1/2. It costs n − 1/4 per
context, saving n/4 overall while still requiring n directions.

## Why this holds

The mean direct no score is at least γ − δ. For each pair, the two
disputed coordinates can supply at most 2δ of combined score difference
by Cauchy–Schwarz and the diameter bound. Sum over all pairs. Every yes
is at least γ, which yields the claimed mean constraint.

Expand the squared scores around the ideal pattern. The linear remainder
on yes entries is nonnegative. The no terms contribute a coefficient
2s + w, which either vanishes or multiplies a nonnegative aggregate by
the mean constraint. Contraction bounds total squared scores by total
squared vector lengths. This proves the error bound. At equality, score
differences span the zero-sum hyperplane for positive δ. The all-yes
context supplies the final independent direction.

Run `sh atlas/check-context-energy.sh` and
`sh atlas/check-tests.sh -p test_context_energy.py`. The independent
rational check sweeps 225 two-context score matrices across 20 parameter
pairs, testing the bound on feasible cases and uniqueness of the optimum.
