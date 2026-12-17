# The critical Lipschitz constant for uniform coordinate marginals

Fix d ≥ 2. Consider densities on the Euclidean unit cube with Lipschitz
constant at most L and every proper coordinate marginal uniform. For
worst-case W₂ error δ → 0 the proposed sharp retained bit orders are

| Fixed parameter | Bits |
|---|---|
| L = 0 | zero, since the law is given |
| 0 < L ≤ 2 | Θ(δ^(−d/2)) |
| L > 2 | Θ(δ^(−2d/3)) |

Constants can depend on d and L. No uniform limit in L is asserted.
The result also holds restricted to smooth strictly positive inputs
without a shared positive floor. The decoder may return a histogram.
The numeral 2 depends on the domain, norm and marginal normalisation.

[Smooth joint](SMOOTH_JOINT.md) and [Thin joint](THIN_JOINT.md) give
the lower order bound throughout the first regime and the upper order
bound throughout the second. Two steps close the remaining gap.

## At L = 2 the corner singularity is integrable

Write τ(u) = min(u,1−u), ρ(x) = max_i τ(x_i). Integrating the Lipschitz
inequality along coordinate i gives

    f(x) ≥ 1 − x_i² − (1−x_i)² = 2x_i(1−x_i) ≥ τ(x_i).

Thus f ≥ ρ. Although the floor vanishes at the corners, the volume with
ρ ≤ u is (2u)^d for 0 ≤ u ≤ 1/2. Hence ∫ 1/ρ = 2d/(d−1).

### A transport bound without a constant floor

In each of a partition of axis-aligned cubes, change density along one
coordinate at a time. Suppose on each such line segment the old and new
densities p,q both dominate cρ, have equal line mass, and their cumulative
masses F,G differ by at most E. Match unnormalised quantiles F(x)=G(y),
suppressing the fixed coordinates. At a cut z between x and y, each
segment from z to an endpoint carries mass at most E under its respective
density. For example if x ≤ z ≤ y then F(z)−F(x) and G(y)−G(z) are
nonnegative and sum to F(z)−G(z) ≤ E.

Along either segment the integral of ρ is at least half the segment
length times ρ(z). Indeed a coordinate attaining the maximum at z is
either constant or has a concave nonnegative tent. Consequently
|x−y| ≤ 4E/(cρ(z)) away from the null set of corners. The mass crossing
the cut is |F(z)−G(z)| ≤ E by monotone matching. Integrate length over
each crossed cut to count squared displacement. Interchanging nonnegative
integrals across matches, cuts and fixed coordinates yields

    W₂² ≤ (4E²/c) ∫ 1/ρ.

This controls a simultaneous line step on the whole cube with W₂ cost
O_d(E) for fixed c. It uses only cumulative masses and also applies to
piecewise constant densities.

### Applying the estimate

Use the [positive-floor encoder](SMOOTH_JOINT.md) with doubled detail
range for L = 2. Take depth D ≥ 1 and leaf side s = 2^(−D). Average
successively over leaf coordinates. A tent averaged over a dyadic
interval of length s ≤ 1/2 is at least half its maximum there and at
least s/2. Thus every partial average dominates ρ/2. The cumulative
change per line is at most 2√d s². The d steps cost O_d(s²) in W₂.

The exact histogram also dominates s/2. For level j with h = 2^(−j),
r = D−j the balanced detail error is at most h 8^(−r)/16. Summed over
all levels this is at most s Σ_{r≥1} 4^(−r)/16 = s/48. During each
correction use successive uniform conditional averages over coordinate
prefixes as in Smooth joint. These averages preserve the sup bound and
each step preserves line masses. Every intermediate density dominates
ρ/4 since the starting histogram dominates both ρ/2 and s/2. Each
line CDF changes by at most 2h² 8^(−r)/16. Summing W₂ costs over levels
and coordinates gives O_d(4^(−D)) by the geometric sum in Smooth joint.
The code still uses O_d(2^(dD)) bits, proving the critical upper bound.

## Every L > 2 permits a low-density open region

Choose 2 < λ < L. On all of real d-space put

    u(x) = product_i sign(1/2−x_i) · min(1, λ min_i |x_i−1/2|).

On a wall set u = 0. The magnitude is λ-Lipschitz. For opposite signs
a separating coordinate wall bounds the sum of magnitudes by λ times
the distance in that coordinate. Hence the signed function is itself
λ-Lipschitz in Euclidean distance. It is odd under each midpoint reflection.
It equals one throughout the corner cube of side a₀ = 1/2−1/λ > 0.

Convolve with a nonnegative smooth radial probability kernel supported
in a ball of radius less than a₀/2. The result v retains the reflection
symmetries, bound one and Lipschitz constant λ by averaging. It equals
one on U = [0,a]^d for a = a₀/2. Reflection gives zero integral along
each full coordinate line of the unit cube.

Use base 1−(1−1/m)v, equal to 1/m on U. On the m^d subcells there
add the signed bumps of Thin joint with amplitude β/m, where
0 < β ≤ min(1/2, a(L−λ)). Their Lipschitz contribution is at most
β/a, preserving the budget. Every marginal remains uniform and the
density stays at least 1/(2m). The localised test in Thin joint now
has mean gap 2β A a^(d+1) H/(m² N), with the same O(1/m) probability
of touching U. Its Hamming argument gives Ω_{d,L}(δ^(−2d/3)) bits.
As L decreases to 2 the available region shrinks, so the constant
need not stay bounded away from zero.

## Verification boundary

[Lean](CriticalJoint.lean) verifies scalar tent and segment bounds,
crossing and cost arithmetic, the sign-wall estimate and the rounded
floor. The integration, smoothing, coupling and asymptotic arguments
are paper proofs. [Tests](test_critical_joint.py) compute exact dyadic
averages of 1−u at λ = 2 and check marginals and decoded floors in
dimensions 2 through 4. Use critical=True on both ends of the
[codec](smooth_joint.py). This mode presupposes the marginal and
regularity conditions. Its local validation cannot certify them.
