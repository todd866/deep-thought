# A spherical registration gate can drift from its mean forever

For the [intrinsic gate](ECHO_GATE.md) take 0 < L < 2R < 2π and
ρ = √(R²−L²/4). Use m distinct log-prime rates, unit direction e,
and turns of the first coordinate as reference. Write C(N) for pulses
over N turns from any fixed starting phase. Put

    μ = V_(m−1) (ρ/(2π))^(m−1) / e₁.

Then C(N)/N tends to μ. A different question is whether |C(N)−Nμ|
stays bounded for all N.

* For m = 2 this holds exactly when μ belongs to ℤ + (e₂/e₁)ℤ.
* For m ≥ 3 it fails for every such R,L and every starting phase,
  even when μ is an integer. The error is sublinear and unbounded in
  absolute value. No claim of monotone growth or stochastic noise follows.

The interval case is the classical Hecke–Ostrowski–Kesten phenomenon.
See [Grepstad and Lev](https://arxiv.org/abs/1404.0165) for background
on bounded remainder sets. Below is a direct argument for this gate.
No priority claim is intended. Counting discrete crossings differs from
integrating the time spent inside a set, as in [Grepstad and Larcher](https://arxiv.org/abs/1603.00207).

## Project the orbit onto a section

Scale all angles by 2π to work modulo one. At each integer first
coordinate, the transverse position advances by α = e_tail/e₁ under
T(x) = x+α on the (m−1)-torus. Both forward and backward orbits are dense
by unique factorisation and the geometric sum for each Fourier mode.
The lattice centres on that plane whose open ρ-balls the lifted line
intersects are counted with multiplicity by

    F(x) = Σ_{k∈ℤ^(m−1)} 1_E(x−k),
    E = {u : ‖u‖² − (u·e_tail)² < (ρ/(2π))²}.

This is squared perpendicular distance to the line. The form has
eigenvalue e₁² along the tail and 1 on its orthogonal complement,
so E is a bounded ellipsoid of volume μ. When plane indices run over
N consecutive turns this counts the qualifying visits up to bounded
endpoint error. Each actual pulse is inside the original ball, within
R/(2π) < 1/2 of its centre's first coordinate. Only endpoint planes
can disagree and F is uniformly bounded. This includes overlapping
transverse projections and excludes tangent inner visits.

## A boundary point without a partner forces drift

Set f = F−μ. For n positive let S_n(x) sum f over the first n iterates
starting at x, with S_0 = 0 and S_{−n}(x) = −S_n(T^{−n}x).
Signed sums concatenate. Call x regular when its entire orbit misses
every projected boundary. These points are dense by the countable
union of null boundaries. Each fixed finite sum is locally constant
at regular points.

Suppose forward prefix errors are bounded by H on one orbit. Taking
differences bounds every forward segment on it by 2H. Density and local
constancy transfer this bound to every regular point and every integer
length, including negative lengths. Let M be the supremum of these
signed sums over regular points only. Choose a fixed integer length k
and a nonempty open patch U where S_k > M−1/4 on regular points.

If x and T^n x are regular and in U, put d = S_n(x), a = S_k(x),
b = S_k(T^n x). Concatenating gives a−d ≤ M and d+b ≤ M, so |d| < 1/4.
This uses a single finite sum near the supremum. No continuity of a
supremum function is required.

Now suppose p on ∂E meets no other translate of ∂E by a vector in
ℤ^(m−1) + ℤα. Pick j < 0 < l with T^j p and T^l p in U. Perturb p
slightly to regular points on opposite sides. Over iterates j through
l−1 only the original boundary changes membership, since the segment
is finite and each iterate meets only finitely many nearby lattice
translates. Both perturbed segments still have endpoints in U. Their
sums differ by exactly one, contradicting the two bounds of 1/4.

For transverse dimension at least two such a p exists. Intersecting
an ellipsoid boundary with any nonzero translate forces a proper
affine hyperplane equation by subtraction of the quadratic forms.
Each intersection has surface measure zero, and the translation group
is countable. No nontrivial integer combination gives a zero translation.
This proves the obstruction in every m ≥ 3.

## Why two oscillators differ

In transverse dimension one the two endpoints differ by μ. Unless
μ ∈ ℤ + ℤα, either endpoint supplies the unpaired p above. Conversely
write μ = h+kα for integers h,k. For the half-open interval (a,a+μ],
the periodised count minus μ is

    {x−a−kα} − {x−a},

where braces denote fractional part. Summation cancels all but at most
|k| terms on each side and has absolute value at most |k|. Opening
the right endpoint changes the count at most once along an irrational
orbit. This proves sufficiency, including widths greater than one.

## An integer-rate example

Take rates log 2, log 3, log 5 and choose ρ² = 4π e₁, with any
ρ < R < π and L = 2√(R²−ρ²). Then μ = 1 exactly. With transverse
offset zero the [section calculation](test_echo_discrepancy.py) gives
prefix error extrema −7 and +27 over the first 100,000 planes.
The section count is subject to the bounded endpoint correction above.
Finite excursions illustrate the argument and cannot establish unboundedness.

[Lean](PhaseEcho.lean) checks the short-return inequalities, the finite
telescoping identity and the planar projection identity. The reduction,
density and boundary arguments are paper proofs. The obstruction concerns
a bounded correction to a constant-rate count. It does not rule out an
event-driven clock or imply a failure of regularity of the smooth orbit.

## Matched control at the same rate

On the identical three-phase orbit, register at each integer crossing
of the first coordinate using the full transverse half-open unit square
as the section. It contains exactly one representative of every
transverse point, so the count over N turns is exactly N. This uses a
different detector with no persistence threshold. To retain the same
positive length L in an example, take R sufficiently close to ρ that
L e₁ < π. Replace the spherical region by a slab of angular width π
in coordinate one, unrestricted in the other coordinates. Each passage
has length π/e₁ > L. The same persistence rule emits once per turn.
Thus the same direction, threshold and mean rate allow zero or unbounded
error depending on the chosen region. The slab does not test simultaneous
alignment of all three oscillators.

[Matched moving thresholds](ECHO_BAND.md) give a curved section detector
with bounded error and a perturbation preserving area and topology.

[Repeatable count witnesses](RETURN_WITNESS.md) give a constructive
proof of the discrepancy implication and a finite record checker.
