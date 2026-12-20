# What can dimension alone tell us about curvature?

A richer record can distinguish more states and still bend an existing plane
in either direction. In this model even the entire sequence of local curvatures
can be prescribed. Restricting how strongly the new coordinates couple to the
old ones gives a sharp limit on how much the curvature can change.

## One underlying system, nested observations

Fix any finite number of blocks. Let the observations be independent
unit-variance Gaussians with mean vector

    (x, y, (x²+y²)/2, z₁, z₁+q₁(x,y), …, zₙ, zₙ+qₙ(x,y)),
    qᵢ(x,y) = (aᵢ x² + 2 bᵢ xy + cᵢ y²)/2.

Every shorter record is the marginal obtained by dropping final pairs. Each
pair adds one identifiable parameter and two real observations. The old
coordinates and their units stay fixed. At the origin we compare the plane
spanned by the x and y coordinate vectors, lifted by zero new components.
It is orthogonal to every added parameter direction there.

For mean F the log likelihood derivative in direction v is
⟨observation − F, dF(v)⟩. Taking the covariance of two such derivatives gives
the Fisher metric ⟨dF(v),dF(w)⟩. Every added pair contributes a square to
the metric on lifted vectors. Even so, sectional curvature can fall.
The x and y tangent vectors remain orthonormal at the origin throughout.

## From the mean map to curvature

The Euclidean [Gauss equation, theorem 8.15](https://www.cis.upenn.edu/~cis6100/Riemann.pdf#page=82)
gives K = ⟨Bxx, Byy⟩ − ‖Bxy‖² in this plane, where B is the normal part of
the second derivative. The initial paraboloid contributes +1. In the new
pair each second derivative has form (0,h). Removing its projection onto
the new tangent direction (1,1) leaves (−h/2,h/2). Distinct blocks occupy
orthogonal coordinate pairs. Hence at the origin

    K₀ = 1,     Kᵢ₊₁ − Kᵢ = (aᵢ cᵢ − bᵢ²)/2.

Holding z fixed while observing both outputs would give twice this increment.
That would measure the curvature of the constrained slice. Allowing z to
vary changes the normal projection even at the same point in the same plane.

## A sharp constraint

Measure the strength of a block by the squared Frobenius norm of its quadratic
Hessian, Sᵢ = aᵢ² + 2bᵢ² + cᵢ², in the specified unit-noise coordinates.
This is a mathematical budget, with no assumed conversion to energy.

    4 Σ |Kᵢ₊₁ − Kᵢ| ≤ Σ Sᵢ.

For any desired increment t, take r = √(2|t|). The triple (r,0,r) realises
a positive step and (0,r,0) a negative one. Both spend exactly 4|t|.
Thus equality is achievable for every prescribed history starting at 1,
simultaneously for all finite prefixes. Crossing below zero requires more
than 4 units of cumulative strength. A return to the original curvature
can conceal substantial intermediate variation.

## Same size, different outcome

The [exact sweep](fisher_sweep.py) uses b = 1/32 for saddle blocks and
a = c = 1/32 for bowl blocks, with other coefficients zero. Alternating
begins with a saddle. All three spend the same strength at each step.
Independent blocks spend zero and keep K = 1.

| Parameters | Saddle | Bowl | Alternating |
|---:|---:|---:|---:|
| 2 | 1 | 1 | 1 |
| 2,050 | 0 | 2 | 1 |
| 2,051 | −1/2048 | 4097/2048 | 2047/2048 |
| 1,048,576 | −510.9990234375 | 512.9990234375 | 1 |

The zero at 2,050 follows from the chosen amplitude. Changing it moves the
zero. This differs from the earlier volume comparison at fixed curvature.
These are local Fisher geometries. No physical phase transition or spacetime
field equation follows. An explanatory model would need an independent rule
for how the couplings arise.

[Lean](FisherLift.lean) checks the quadratic differences, projection algebra,
Gauss contributions, recurrence and optimal budget. The likelihood calculation,
smooth embedding and application of the Gauss equation above are paper steps.
Run `sh atlas/check-fisher-lift.sh` and `python3 -B atlas/fisher_sweep.py`.
