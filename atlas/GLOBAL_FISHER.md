# When matching local curvature hides opposite signs farther out

Two records can agree on the dimension, the minimum coupling cost and the
curvature at the origin at every step, yet disagree on whether a negative
region exists. The missing distinction in this family is the relative
orientation of the couplings.

Start with the [nested Gaussian observations](FISHER_LIFT.md). Add two
quadratic blocks. Both models use xy/2 first. One repeats xy/2, the other
uses (x²−y²)/4, a rotation by 45 degrees. Both give the origin history
1, 7/8, 3/4. Each step spends 1/2 in squared Hessian norm, saturating the
previous bound. The repeated model has positive horizontal sectional
curvature everywhere. The rotated model has positive curvature inside
x²+y² = 24, zero on that circle and negative curvature outside it.

The radius uses the original parameter coordinates. It is not a Fisher
geodesic distance. The metric stays nonsingular across the circle.

## Which plane is compared?

Rotate each observation pair (z,z+q) orthogonally into
((2z+q)/√2,q/√2). The first coordinate is a free parameter because z is
unrestricted. The full mean manifold therefore splits isometrically into
flat directions and a graph above (x,y) with heights (x²+y²)/2 and qᵢ/√2.
We compare the plane orthogonal to the free directions. At the origin this
agrees with the original lift. Elsewhere the lift adjusts z to hold the
first rotated coordinate constant. A section at constant z has different
geometry. Planes containing a free direction are flat in the product.

## General sign criterion

Write each added saddle as qᵢ = aᵢ(x²−y²)/2 + bᵢxy. Put

    P = Σ aᵢ²/2,   Q = Σ bᵢ²/2,   R = Σ aᵢ bᵢ/2,
    S = P + Q,     J = PQ − R².

S is one quarter of the earlier total coupling budget. J is the determinant
of the two-column coefficient Gram matrix with the indicated scaling.
It vanishes exactly when all coefficient pairs lie on one line through zero,
including opposite signs. A common rotation of the original plane leaves
both quantities unchanged.

For the graph above let D be the determinant of its induced metric. Then

    K(x,y) D(x,y)² = 1 − S − 2J(x²+y²),    D > 0.

The numerator is radial. D can depend on direction. With S < 1 a negative
region exists exactly when J > 0. Even tiny misalignment can suffice on an
unbounded domain, since the crossing radius grows without bound as J tends
to zero at fixed S. No reversal can occur for S²(x²+y²) ≤ 2(1−S).
This bound is sharp because equal orthogonal coefficient pairs give J=S²/4.

## Derivation and verification boundary

Write X,H,Y for the height vectors of second derivatives xx, xy, yy. The
graph tangent columns have height parts xX+yH and xH+yY. Their full Gram
matrix M includes the identity from the base coordinates. To project a
height vector W off the tangents, take its two tangent dot products w and
subtract the tangent combination with coefficients M⁻¹w. Thus the normal
inner product of U,V is U·V − uᵀM⁻¹v. Apply the Euclidean Gauss equation
to the normal pairs (X,Y) and (H,H), subtract and divide by D = det M.

[Lean](GlobalFisher.lean) verifies the two-variable linear solve, Gram
updates, resulting adjugate expression and sign criteria including the
protected disk. The Fisher identification, product splitting and use of
the Gauss equation are paper arguments. The tests independently reconstruct
the full mean vectors, project off all tangent columns in exact rational
arithmetic and check points inside, on and outside a sign boundary.

Run `sh atlas/check-global-fisher.sh` and `sh atlas/check-tests.sh -p '*fisher*.py'`.
