# When two optimal comparisons cannot fit in one record

Consider three contexts with answers 10, 11 and 01. Require the distance
between every pair of context vectors to be at most one. Set the curvature
margin to one. Assume the direct readout cannot amplify Euclidean distances.

Each comparison with 11 can individually attain mixed cost one. Can both
do it together? The first optimal comparison must use its entire unit of
separation in the second coordinate. The other must spend its unit in the
first coordinate. The endpoints are therefore at least √2 apart, violating
the common diameter. This holds in any number of normal dimensions.

The diameter requirement itself is feasible. Set every direct score to one
and subtract two for each no. All three vectors can then coincide. What
fails is simultaneous optimality.

## Sharp pair bound

Use the [finite resolution model](FINITE_RESOLUTION.md). The direct score
vector P(x) has entries uᵢ · vₓ. Require ‖P(x)−P(y)‖ ≤ ‖vₓ−vᵧ‖ for all
inputs to the linear readout. This fixes the scale. Without a gain bound,
rescaling v down and u up preserves all answers at arbitrarily small distance.

Suppose the answers differ on k questions and the vectors are at most R
apart. For k positive and margin γ positive, the least possible sum of
squared mixed coefficients for the two words is

    max(0, 2γk − R√k).

Take δ = min(2γ, R/√k). The Lean formulation uses squared radius kδ².
For a larger radius the zero-cost witness at δ = 2γ still fits. The witness
uses n normal dimensions for n questions and serves every other word at zero
mixed cost. The bound holds in arbitrary dimension. Identical words need no
correction in this construction.

Write w = x−y for the signed binary differences and g = P(x)−P(y). Adding
the margin inequalities gives 2γk ≤ Hₓ + Hᵧ + w · g. Cauchy–Schwarz bounds
the last term by R√k. With unit question axes one can keep each yes at γ,
each shared no at −γ and each disputed no at γ−δ before correction.

## What near-optimality determines

For squared radius kδ² and excess pair cost E above k(2γ−δ),

    ‖g − δw‖² ≤ 2δE.

At equality in the cost bound every direct score difference is fixed.
The hidden coordinates can still vary. The Lean theorem `chain` adds these
forced differences along two optimal comparisons at a common δ to obtain
the endpoint obstruction above. These are constraints on a quadratic graph
at one point. They do not assume physical dynamics or identify cost with heat.

[Lean proofs](PairDistance.lean) · Run `sh atlas/check-pair-distance.sh`.
