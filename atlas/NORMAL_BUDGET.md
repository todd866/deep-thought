# The exchange rate between normal dimensions and mixed coupling

In the [curvature table](CURVATURE_TABLE.md), choose n question axes and
one context axis for each of the 2ⁿ Boolean words. Work at the origin of
a quadratic graph with d normal directions, 1 ≤ d ≤ n. For each question
i and word x the scalar Gauss expression is

    Kᵢₓ = ⟨uᵢ,vₓ⟩ − ‖hᵢₓ‖².

Require K ≥ γ for yes and K ≤ −γ for no, with γ > 0. The exact minimum of
the largest per-word sum of squared mixed coefficients is

    min maxₓ Σᵢ ‖hᵢₓ‖² = 2γ(n−d).

Thus for nonnegative budget B the largest n is d + floor(B/(2γ)).
Each additional normal direction can replace one question's worth of
mixed coupling. For ten questions at margin one, the peak costs are 18,
12, 4 and 0 at one, four, eight and ten normal directions respectively.

## Why arbitrary vectors cannot improve this

The all-yes word supplies a direction in which every uᵢ has strictly
positive projection. Start with weight one on each uᵢ. Whenever more than d
weights are positive, choose a linear dependence among those vectors. Orient
its coefficients to have nonnegative sum. Some coefficient must be negative,
by projecting onto the all-yes direction. Move along the dependence until
the first weight reaches zero. This keeps the vector sum unchanged, never
decreases total weight and removes at least one active vector.

The remaining weights wᵢ are nonnegative, sum to at least n and have at
most d positive entries. Pick the word answering yes exactly where wᵢ ≥ 1.
For that word write zᵢ = ⟨uᵢ,vₓ⟩. The margin constraints give

    ‖hᵢₓ‖² ≥ γ(wᵢ+1−2·1[wᵢ>0]) + (1−wᵢ)zᵢ.

The last terms sum to zero by construction. The rest sum to at least
2γ(n−d). This witness works even when pure coefficients are unbounded.

## Attainment

Partition the questions into d nonempty groups, assigning one coordinate
vector to each group. Set its word coefficient to +γ if any member says
yes and −γ otherwise. Only a no in a group containing a yes needs a
correction. Give it squared mixed norm 2γ. At least one member of every
group is free, so the peak cost is at most 2γ(n−d).

## Scope

This exact peak trade-off extends the [one-normal result](CURVATURE_COST.md).
It concerns a designated set of planes. It leaves the n + 2ⁿ tangent axes,
the pure coefficients and the cost of preparing the table unpriced. The
margin protects against additive error in curvature. The budget is a squared
coefficient norm in a fixed basis, with no assumed conversion to heat or bits.

[Lean](NormalBudget.lean) proves both directions in `exactBudget` for the
Gauss expression. The embedding interpretation remains on paper.
Run `sh atlas/check-normal-budget.sh` and
`sh atlas/check-tests.sh -p 'test_multi_normal.py'`.
