# Two rounds, three states, exactly one quarter

For one phase in the [private-draw model](PRIVATE_PHASE.md), the best
uniform fraction of ideal contrast with three states and two rounds is
**1/4**. This allows arbitrary state-dependent stochastic updates and
terminal sign decoders. The input pair is fixed before any random draws.
The guarantee averages over fresh private draws and the independent
uniform test angle. No shared seed or external memory is available.

The [cyclic chord construction](SUFFIX_LOSS.md) attains 1/4. The new
part is an upper bound without cyclic symmetry. The argument uses the
topology of a loop of nested triangles.

## Why the inner triangle must turn

Let e(t) = (cos t, sin t) and R(t) be planar rotation. Each terminal
state has a decoder vector in the closed unit disk, since expanding
the normalised cosine score gives a linear function of e(t) whose
absolute value is at most one. Let T be their convex hull. Write
pᵢ(x) for the probabilities after input x and qᵢ(y) in T for the
conditional mean terminal vector starting the second round in i.
Suppose the score satisfies

    Σᵢ pᵢ(x) qᵢ(y) · e(x+y) ≥ α > 1/4     for all x,y.

We may take the qᵢ continuous and periodic. Sample the second transition
on a circular mesh of spacing η < α−1/4, then interpolate transition
probabilities linearly between adjacent samples. At either endpoint
using e(x+y) instead of the endpoint direction costs at most η by
the unit norm bound. Interpolation therefore retains β = α−η > 1/4.
The first update needs no regularity.

Set zᵢ(y) = R(−y) qᵢ(y). Every convex combination of triples z(y),
using the same weights for each row, is a triangle containing the
centred disk of radius β. Indeed its support in direction e(x) is at
least the score with weights pᵢ(x), which are independent of y.
The disk inclusion follows by separation. In particular no row of
any such combination can be zero, since a triangle with a zero
vertex cannot contain the origin in its interior.

Thus for each i the compact convex hull of the loop zᵢ avoids zero.
A strict separating line through zero puts the loop in an open
half-plane, so it has a continuous periodic argument in an interval
of length π. Adding y to that argument shows qᵢ winds once around
zero. In particular qᵢ meets every ray. At every y the triangle of
the three qᵢ lies inside T and contains the same centred disk.

Equivalently, choose axes with the desired ray horizontal and let t be
the angle of the rotating separating normal. Write (X(t),Y(t)) for
the row qᵢ after the corresponding parameter shift. Then
X(t) cos t + Y(t) sin t > 0. On [−π/2,π/2] the vertical component
changes sign. At any intervening zero the horizontal component must be
positive. This is the intermediate-value version checked in Lean.

## A ray that no inner vertex can reach

Enlarge T by moving each vertex radially out to the unit circle.
Radial extension preserves containment because the origin is interior
(rescale its positive barycentric weights and normalise). Choose the
widest angular gap between consecutive vertices and rotate its bisector
to the positive horizontal ray. The vertices are now

    (a,b), (a,−b), (−u,v),   b > 0,   a²+b² = u²+v² = 1.

Write the gap as 2γ. It lies in [2π/3,π) since the origin is interior.
Hence β ≤ a = cos γ ≤ 1/2. The third vertex angle lies between
2π−3γ and 3γ since neither other gap is larger. Consequently
u ≥ −cos(3γ) = 3a−4a³ ≥ 2a.

At a meeting of the chosen ray, extend that inner vertex to X = (a,0).
The enlarged inner triangle still contains the β disk. Its other
vertices Y and Z must lie strictly above and below the axis respectively.
For either point (x,y) set q = (a−x)/(a+u). Membership in T gives

    0 ≤ q ≤ 1,     |y−qv| ≤ b(1−q).

The line from X to this point supports the inner triangle, so its
distance a|y| / √((a−x)²+y²) from zero is at least β > 1/4. Thus

    |y| > Lq,    L = (a+u)/√(16a²−1).

Here L ≥ |v|. Indeed L² ≥ 9a²/(16a²−1) ≥ 3/4 and u ≥ 2a > 1/2.

Mix Y and Z with positive weights λ and 1−λ to reach the axis.
Write P = λq_Y, Q = (1−λ)q_Z and t = λy_Y = −(1−λ)y_Z.
Then t > L max(P,Q). Adding the weighted outer bounds gives

    b ≥ 2t + b(P+Q) + v(Q−P) > (L+b)(P+Q),

using |v| ≤ L. So the axial intercept of YZ satisfies

    x₀ = a−(a+u)(P+Q) > a−(a+u)b/(L+b) ≥ −1/4.

For the last inequality it suffices that
b(4u−1)/(a+u) ≤ (4a+1)/√(16a²−1). The left side increases with u.
At u = 1, squaring and cancelling positive factors reduces this to

    9(1−a)(4a−1) ≤ (1+a)(4a+1),

whose slack is 10(2a−1)². But the triangle intersects the axis
in [x₀,a], excluding (−1/4,0). This contradicts disk containment.

## Scope

The strict inequality is essential. An equilateral triangle on the unit
circle and its medial triangle give equality in the ray calculation.
For m > 2, apply [suffix averaging](SUFFIX_LOSS.md) to rounds 3
through m. Each effective decoder has norm at most sinc(π/3)^(m−2).
Rescaling it to the unit disk and applying this two-round result yields

    2^(−m) ≤ optimum ≤ sinc(π/3)^(m−2) / 4.

The lower bound is the cyclic construction. The [area proof](PHASE_AREA.md) closes the
longer-horizon gap at this lower bound.

[Lean](TriangleBarrier.lean) checks the ray crossing given a rotating
separator and the contradiction from the reduced triangle inequalities.
The construction of the separator, interpolation and geometric reduction
are written arguments. [Tests](test_triangle_barrier.py) check the
limiting geometry and the chord construction independently.
