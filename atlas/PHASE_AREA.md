# Three states retain exactly half per round

In the [private phase model](PRIVATE_PHASE.md) with one phase and at
most three states, the best guaranteed fraction of ideal contrast after
m ≥ 1 rounds is

    α* = 2^(−m).

The guarantee is for every fixed tuple of input angles, averaged over
fresh private draws and a final independent uniform test angle. State
updates may depend on the current state, angle and round. There is no
hidden shared memory. The [cyclic rule](SUFFIX_LOSS.md) attains this
fraction. The upper bound here allows arbitrary stochastic matrices
and arbitrary sign decoders. It extends the [two-round obstruction](TRIANGLE_BARRIER.md).

The key is to measure the area of the decoder triangle. At each backward
step with at least one earlier input still free, some choice of angle
reduces that area to at most one quarter. The selected angles depend on
the reader, never on its private draws.

## Coordinates and area

Let Δ be the triangle with vertices 1, ω, ω² where ω = exp(2πi/3).
Identify an ordered triple of complex numbers with the unique real
affine map F taking these three vertices to the triple. Write

    F(w) = c + f w + g conjugate(w),
    f = (1/3) Σⱼ ω^(−j) F(ω^j),     det F = |f|² − |g|².

Here det refers to the linear part. These identities follow by summing
the cube roots and expanding the two real coordinates. Absolute
determinant is the area ratio to Δ. Choose positive orientation by
reordering vertices when needed.

Each terminal state gives a vector of modulus at most one as in the
[simplex bound](PHASE_CEILING.md). Hence the initial backward area
ratio D is at most one by the formula for f. All triangles in the
argument are nondegenerate whenever the guaranteed contrast is positive,
since varying one remaining input forces support in every direction.

We may assume continuous periodic transition matrices. Replace each
by linear interpolation on a circular mesh of spacing η. For any fixed
history the resulting law is a convex combination of laws at grid
histories, by multilinearity of matrix products. Their total phases
differ from the desired one by at most mη modulo full turns. Unit
decoder norms limit the loss to mη. Take η arbitrarily small with
β = α−mη > 0.

## The rotating constraint

Suppose k ≥ 2 inputs remain, with an outer decoder triangle F(Δ).
For last angle y let qⱼ(y) be the three conditional mean decoder
vectors from the three preceding states. They lie in F(Δ). Derotate
each by exp(−iy). The resulting ordered triple is a valid decoder for
the first k−1 inputs with guarantee β, since the last angle has been
fixed and subtracted from the score. This assertion also holds for
**every convex mixture of the derotated triples**. The law of the
preceding state for a fixed prefix is independent of y, and the
inequality is linear in that decoder.

Every such mixture contains the centred disk of radius β in its convex
hull of three vertices, by testing all prefix phases. Its determinant
is nonzero. The family of mixtures is convex and hence connected, so
all determinants have the same sign. Choose a single ordering making
them positive. The first coefficient of each mixture is then nonzero.
Since extraction of this coefficient is linear, the convex hull of the
derotated first coefficients avoids zero. It is compact by continuity
and finite dimension. A fixed direction strictly separates it from zero.

Write the triple q(y) before derotation as F composed with

    A_y(w) = c_y + a_y w + b_y conjugate(w).

Then A_y maps Δ into Δ and has positive determinant. In particular
|b_y| < |a_y| and a_y lies in Δ, since its formula averages three
points of Δ rotated by cube roots. Thus Re a_y ≥ −1/2.

The physical first coefficient before derotation is

    f a_y + g conjugate(b_y) = f a_y z_y,
    z_y = 1 + g conjugate(b_y)/(f a_y).

Since |g| < |f|, this continuous correction satisfies Re z_y > 0.
The fixed separating direction and phase of f amount to a constant
shift of the parameter. Writing t for y plus that shift and relabelling
the functions, we have for all real t

    Re(a_t z_t exp(−it)) > 0.

If |a_t| > 1/2 everywhere, the bound on its real part keeps a_t off
the nonpositive real axis. Both a_t and z_t then have continuous
bounded principal arguments. Their sum minus t must pass through π
by the intermediate value theorem, contradicting strict positivity.
So some y satisfies det A_y ≤ |a_y|² ≤ 1/4. Derotation preserves
area. Use that particular derotated triangle for the next backward
step. Its vertices remain in the unit disk.

## Closing the recursion

After m−1 steps the remaining triangle contains the centred β disk
and has area ratio D ≤ 4^(1−m). To see why D ≥ 4β², let G be its
positively oriented inverse map to Δ, with first coefficient u and
opposite coefficient v. Then |u|²−|v|² = 1/D. For every phase θ,

    β exp(iθ) u = (1/3) Σⱼ ω^(−j) G(β exp(iθ) ω^j)

lies in Δ. The leftmost real projection of Δ is −1/2, so β|u| ≤ 1/2.
Combining gives 4β² ≤ D and β ≤ 2^(−m). Let η tend to zero.

This is a bound on worst-history expected contrast, not on the phase
error of every random trajectory. The argument uses the three vertices
in an essential way. With more states a decoder can keep a disk inside
its convex hull even as some ordered triple degenerates.

[Lean](PhaseArea.lean) checks the positive-real correction,
the continuous angle obstruction, the
quarter factor given the rotating constraint, the inverse determinant
inequality and the horizon recursion. The reader-to-affine reduction,
convex separation and coefficient identities remain written proofs.
[Tests](test_phase_area.py) exercise the geometric identities and
attainment numerically.

[Several channels](PHASE_VOLUME.md) admit a volume bound via a topology
change in the space of stochastic transition matrices.
