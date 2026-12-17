# Joint phase records on a flat torus

Use d ≥ 2 oscillators with phases in turns, the Euclidean product of
unit-circle geodesic distances, and probability density f with respect
to normalised volume. Assume every proper coordinate marginal is uniform
and Lip(f) ≤ L. The proposed worst-case bit orders for W₂ error δ → 0 are

| Fixed L | Bits |
|---|---|
| 0 | zero |
| 0 < L ≤ 4 | Θ(δ^(−d/2)) |
| L > 4 | Θ(δ^(−2d/3)) |

The [unit cube](CRITICAL_JOINT.md) has its transition at 2. The change
comes from the mean distance along a fibre. The largest mean distance
from a point on the unit interval is 1/2, whereas on a unit circle it
is always 1/4. This comparison fixes circumference and side length at
one. It makes no claim about a universal dimensional constant or the
dynamics that produce a particular phase distribution.

## The critical case needs a moving centre

For any coordinate i, the line integral of f through each x is one.
Consequently |f(x)−1| ≤ L/4. For L < 4 the proof with a positive floor
applies. At L = 4 the following estimate localises the zeros without
assuming a preferred origin.

Take x,y with maximum circular coordinate separation a ≤ 1/(4d).
Choose a coordinate attaining a and orient its unit direction e toward y.
For z = x+te and 1/4 ≤ t ≤ 1/2,

    dist(z,y)² ≤ t² − 2ta + da² ≤ (t−a/2)².

The first inequality uses the chosen lifts as a candidate path.
Along the full circle −1/2 ≤ t ≤ 1/2 the nonnegative deficit
f(x)+4|t|−f(x+te) integrates to f(x). On the indicated quarter it
is at least f(x)−f(y)+2a. Hence 3f(x)+f(y) ≥ 2a.

Partition the torus into a fixed number of cubes of side ≤ 1/(4d).
At a minimum x of f on any closed patch, every y in the patch satisfies

    f(y) ≥ ‖y−x‖∞ / 2.

In particular there is at most one zero per patch. In fact any two
distinct zeros must be more than 1/(4d) turns apart in at least one
coordinate by the deficit inequality. A partition into (4d)^d patches
therefore bounds the number of zeros, without claiming optimality. The integral of 1/f
is bounded by a constant depending only on d, since the reciprocal of
the maximum norm is integrable near a point in dimension d ≥ 2.
Indeed on successive shells of radius 2^(−k) the integrals are bounded
by a constant times 2^(−k(d−1)). The same minimum argument on any
dyadic leaf of side s ≤ 1/(4d) gives mean density at least s/8 by
averaging half the distance in even one coordinate.

## A transport estimate using only the source reciprocal

On a segment, match two densities p,q of equal mass by cumulative
functions F,G with sup gap E. For matched x,y the source mass between
the endpoints is |F(y)−F(x)| = |F(y)−G(y)| ≤ E. Cauchy–Schwarz gives

    |x−y|² ≤ E ∫_[min(x,y),max(x,y)] 1/p.

At any cut z the mass of pairs crossing it is |F(z)−G(z)| ≤ E by
monotone matching. Interchanging integrals gives a total squared cost
at most E² ∫ 1/p. This also works for simultaneous line moves on a
partition, using the same E and integrating over transverse positions.
Using segment distances can only overestimate the torus cost.

## Coding at L = 4

Use the [balanced density code](SMOOTH_JOINT.md) with range for L = 4.
Take s = 2^(−D) ≤ 1/(4d). Replacing f by its leaf averages one coordinate
at a time has line CDF error at most 4√d s² per step. Jensen's inequality
bounds the integral of the reciprocal of each partially averaged density
by the original integral. The total W₂ cost is O_d(s²).

At level j with h = 2^(−j), r = D−j, each balanced detail error has
magnitude at most h 8^(−r)/16. The sum of these bounds is at most s/48.
Apply the corrections by successive coordinate prefix averages as in
Smooth joint. Every intermediate density is at least half the exact
leaf average, so the reciprocal integral stays uniformly bounded.
The per-step CDF error is at most 2h² 8^(−r)/16. Its sum over levels is
O(s²), proving W₂ error O_d(s²) using O_d(s^(−d)) bits.

## The other bounds

For any fixed positive L the [smooth sign construction](SMOOTH_JOINT.md)
extends periodically because perturbations vanish near cell edges. Its
test functions are globally 1-Lipschitz for the torus metric by integration
along shortest paths. It gives the first lower bound. [Thin joint](THIN_JOINT.md)
gives the second upper bound by cutting the torus into a cube.

For L > 4 choose 4 < λ < L. In each circle put walls at 1/4 and 3/4.
Give the arc containing zero positive sign and the other arc negative
sign. Multiply the signs across coordinates and multiply by the smaller
of one and λ times distance to the nearest wall. The signed function
is λ-Lipschitz. Opposite signs force any shortest path to meet a wall.
A half-turn in any one coordinate negates it. It equals one on a box
of positive radius 1/4−1/λ around zero in the maximum norm.

Periodic convolution with a smooth probability kernel of sufficiently
small support preserves the sign symmetries, bound and Lipschitz constant,
and leaves a smaller open plateau. Use this function v in the base
1−(1−1/m)v with localised bumps on an interior subcube as in
[Critical joint](CRITICAL_JOINT.md). The bumps and test functions extend
periodically and preserve the marginal constraints. The same localised
mass argument gives the second lower bound even with smooth positive inputs.

## Verification scope

[Lean](PhaseTorus.lean) checks scalar geometry, deficit, floor and cost
inequalities. The measure, transport and coding arguments are paper proofs.
[Tests](test_phase_torus.py) check periodic dyadic averages, wraparound
differences, decoded floors and exact line coupling costs for 256 pairs
of histograms. The [codec](smooth_joint.py) accepts critical="torus" at
both ends with shared dimension and depth. It expects joint cell averages,
not a time series or access to the proper marginals alone.
