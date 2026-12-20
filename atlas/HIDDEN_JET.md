# What the three readings depended on

[Three exact readings](FISHER_INVERSE.md) recover a horizontal curvature map
when every hidden coupling is a trace-free quadratic. Allow a polynomial
interaction of unrestricted degree and even exact local derivatives through
any finite order can leave the sign of nearby curvature unresolved.

## What the observer gets

Give the observer any finite set of sample locations and any finite order m.
Include the origin if desired. In the same ambient space compare two
unit-covariance Gaussian families with mean

    F(x,y,z) = (x,y,(x²+y²)/2,z,y P(x)).

The reference has P = 0. For any ε > 0 and M > 0 we can choose a polynomial
and a location (L,0) with 0 < L < ε such that

- The two mean maps and all their partial derivatives through order m agree
  at the samples. In fact they agree along each entire sampled x-coordinate.
- Even at (L,0) the means and first derivatives agree. Every directional
  Fisher length there is identical.
- At that point the horizontal sectional curvature is positive in the
  reference and below −M in the other model.

This holds with three parameters throughout. Both maps are smooth graphs
with an identity block, so their metrics are everywhere positive definite.
Each counterexample has finite curvature at the chosen point. The quantifiers
allow a different polynomial for each requested bound and sample set.

## The construction

Take k ≥ max(2,m+1) and choose L different from every sampled x-coordinate.
For a desired slope A put

    P(x) = A (x−L) ∏ᵢ ((x−xᵢ)/(L−xᵢ))ᵏ.

At each xᵢ, derivatives of orders 0 through k−1 vanish. At L the value is
zero and the derivative is A. Using k ≥ m+2 also matches derivatives of the
metric through order m, since the metric uses first derivatives of the mean.
For curvature observations one can raise the order by two. A deterministic
adaptive procedure that terminates after finitely many such queries on the
reference can be run there first. Matching that transcript reproduces every
subsequent choice by induction. This argument does not apply to measurements
over open regions or to a given uniform bound on degree or derivatives.

## Curvature calculation

As in the [Gaussian derivation](FISHER_LIFT.md), the Fisher metric is the
induced Euclidean metric. At (L,0) with P(L) = 0 the horizontal tangent
columns are (1,0,L,0,0) and (0,1,0,0,0). The z direction is independent.
Both pure second derivatives are the third coordinate vector. Its normal
projection has squared length 1/(1+L²). The mixed second derivative is A
times the last coordinate vector and already normal. The Gauss equation gives

    K = (1/(1+L²) − A²)/(1+L²).

Taking A² = 2 + M(1+L²) puts K below −M. Increasing A is free in this
construction. A physical application would need a reason to permit that
scale of coupling.

[Lean](HiddenJet.lean) proves the polynomial derivative identities,
vanishing at arbitrary finite order, the directional metric equalities,
normal projection algebra and the quantified result for this Gauss
expression. The Gaussian identification, multivariable interpretation and
adaptive transcript argument are paper steps. Run `sh atlas/check-hidden-jet.sh`
and `sh atlas/check-tests.sh -p 'test_hidden_jet.py'`.
