# A flat detector response can hide a rotating circle

The [noise calibration result](FINITE_ARCHIVE.md#how-precise-must-the-noise-calibration-be)
concerns the dimension of a particular isotropic linear readout. Here
two different state spaces give the same record even for adaptive
observers. Extra access to a physical phase reference distinguishes them.

## What the flat response identifies

Take one isotropic direction on the unit sphere in real dimension d ≥ 2.
For an independent centered additive perturbation Z supported in
[−1/2,1/2], the firing probability is E C(1/2−Z), where C(t) is the
upper tail of the clean projection. On (0,1) its derivative is
−c(1−t²)^((d−3)/2) for a positive normalizer c. Thus C is strictly
concave in dimension two, affine in three and strictly convex above
three. Jensen's inequality makes any nonconstant such noise decrease,
preserve or increase the mean hit probability respectively. In dimension
three C(t) = (1−t)/2, so the mean remains 1/4 for every such noise law.
This generalizes the uniform-radius calculation. It concerns one hit
rate, with no claim that every statistic is unchanged.

## Two worlds with the same public record

In the first world the state is a unit vector r in three real coordinates.
In the second, two complex oscillators (z,w) satisfy |z|² + |w|² = 1.
The public record of the second is the classical [Hopf map](https://www.seas.upenn.edu/~jean/diffgeom-spr-I.pdf#page=144)

    H(z,w) = (2 Re(z conjugate(w)), 2 Im(z conjugate(w)), |z|²−|w|²).

It maps the three-sphere onto the two-sphere. Each record fixes both
magnitudes and the complex cross product. Its entire inverse image
consists of simultaneous rotations (λz,λw) for |λ| = 1, including at
the poles. This circle bundle is nontrivial. A continuous global section
would make multiplication by λ a continuous bijection from S² × S¹
onto S³, hence a homeomorphism by compactness. Their fundamental groups
are respectively the integers and the trivial group.

Initialize r = H(z,w). Between observations let the pair rotate by
any common phase while r stays fixed. A common rotation has an inverse
and can vary at every step. Allow the observer to choose any function
of the public coordinates and past responses. Couple the observer's
random seed and measurement errors in both worlds. Equal histories
produce the same next question, clean answer and noisy response by
induction. This includes all threshold and calibration experiments
using only the public coordinates. A continuous public rotation can
also be included, for example rotating z alone by a prescribed angle
and rotating r around its third axis by that angle.

The same equivalence holds in law for isotropic initial states.
Write z = √s exp(iα), w = √(1−s) exp(iβ). The induced metric has
diagonal entries 1/(4s(1−s)), s, 1−s in these coordinates. Its volume
density is constant, so s is uniform on [0,1] and α,β are independent
uniform angles. H has uniform height 2s−1 and independent uniform
longitude α−β, precisely the uniform sphere law. A quadratic measurement
of four real coordinates therefore reproduces the linear three-coordinate
response. The intrinsic state dimensions are three and two.

## How much extra access breaks the ambiguity?

Suppose the full public record is given exactly, real readings have
unlimited precision, and the extra sensors can refer to an external
phase standard. For a static snapshot the following costs are sharp.

| Extra measurement interface | Minimum additional real readings |
| --- | ---: |
| Globally continuous transcript on S³ | 4 |
| Select a continuous sensor pair from the public record | 2 |

For the first row, every continuous map S³ → ℝ³ identifies an antipodal
pair by [Borsuk–Ulam](https://web.ma.utexas.edu/users/vandyke/notes/gordon_alg_top/main.pdf#page=95).
The public coordinates already agree on that pair. Padding with zeroes
handles fewer readings. Reading both complex coordinates suffices.

For the second row, read z when the public height is nonnegative, w
otherwise. Its magnitude is at least 1/√2. Given C = z conjugate(w),
recover w = conjugate(C/z) or z = C/conjugate(w), respectively.
This choice switches discontinuously at the equator. The public record
specifies the branch, so no extra branch bit is required. One reading
continuous on the chosen circle cannot distinguish antipodes there
by the intermediate value theorem. Arbitrary discontinuous encodings
within a circle are excluded.

If the height used for selection has error at most ε < 1, the chosen
coordinate has squared magnitude at least (1−ε)/2. For two points in
one fiber, their distance in the chosen complex coordinate is exactly
their full Euclidean distance times that coordinate's magnitude.
The resulting inverse distance factor is at most √(2/(1−ε)). This is
a within-fiber statement with a shared branch. It does not bound errors
in reconstructing the entire public record.

### More oscillators

For a unit complex n-vector v give the observer the rank-one matrix
vv*. Its fibers are common phase circles. A globally continuous extra
transcript still needs 2n real readings by the same antipodal argument
on S^(2n−1). Selecting a largest diagonal entry and reading the associated
complex coordinate always suffices in two. Divide its matrix column by
the conjugate of that coordinate. Its magnitude is at least 1/√n, giving
a within-fiber inverse distance factor at most √n. The public matrix,
sensor switching and phase reference are real resources in this result.
The flat three-coordinate distribution above concerns only n = 2.

[Lean](ObserverHopf.lean) checks the sphere identity, common rotation,
its inverse, the exact fiber equivalence and the two-coordinate selection
and distance bounds. [Exact tests](test_observer_hopf.py) check 625
rational state and rotation pairs under three selection errors, including
a pole where reading a fixed oscillator fails. The topology, distribution
and general n arguments are written deductions. The construction assumes
absolute phase is meaningful relative to an external reference. When
phase is a gauge redundancy the two representatives describe the same
physical state.

## How much phase can identical snapshots hide?

Impose a new dynamical restriction. Let p(t) be a piecewise smooth
unit complex pair with speed at most V. Require its velocity to be
orthogonal to ip(t) in the real Euclidean metric. This is horizontal
motion in the Hopf bundle. It forbids direct common phase rotation.
Assume exact instantaneous public observations H(p), including both
endpoints of a time interval of duration T. The following bound is
for the transcript in which every snapshot agrees.

The hidden phase can still change by **any angle** when

    (VT/π)² ≥ 2n−1

for n equally spaced gaps (n+1 snapshots). Equality counts. If this
inequality fails, equal spacing minimizes the worst possible final
phase displacement. No deterministic adaptive timing policy can do
better on this transcript. The phase is relative to the starting
state and is observable only with a reference.

### One gap

Let x = VΔt/π and measure principal phase magnitude φ in units of π.
The attainable phases form the closed symmetric arc of radius

    f(x) = 1 − √(1−x²)    for 0 ≤ x ≤ 1,
    f(x) = 1              for x ≥ 1.

This uses the known vertical distance formula in
[Baudoin and Wang, Remark 3.11](https://arxiv.org/pdf/1112.3084#page=16).
Here is a direct argument to make the speed convention explicit.
Conjugate if necessary so the endpoint is exp(iπφ) times the start.
Rescale the gap to s in [0,π], giving speed at most x. Multiply the
path by exp(ias) with a = 1−φ. Its endpoints are antipodal. By
horizontality its squared speed is at most x²+a². Every path between
antipodes on the unit sphere has length at least π. Hence
x² ≥ 1−a² = φ(2−φ).

For attainment, set b = √(1−a²) and use the path

    p(s) = exp(−ias) (cos s + ia sin s, b sin s).

It starts at (1,0) and ends at (exp(iπφ),0). After removing the
common factor its derivative has components −b² sin s and
b cos s − iab sin s. Its speed is b and the vertical velocity is zero.
Conjugation reverses the sign. A fixed complex unitary change of basis
allows any start. The projected curve generally moves between samples.
A continuously constant public trajectory would force a horizontal
lift to stay fixed. The hidden change here comes from traversing a
loop, a phenomenon called holonomy.

### Combining gaps

Let xⱼ = VΔtⱼ/π and A = VT/π. The exact final phase radius in units
of π is min(1, Σⱼ f(xⱼ)). Concatenation adds the phase increments and
each interval of increments is attainable independently. This also
applies to a deterministic adaptive observer. Run it on a constant
public record and then fill its chosen gaps with those loops. Each
loop returns to that record, so none changes the next sampling choice.

If any xⱼ ≥ 1, the whole circle is possible. Otherwise f is convex
and the sum is minimized at equal spacing. When A/n < 1 this gives

    min(1, n − √(n²−A²)).

It reaches one exactly when A² ≥ 2n−1, also true for A ≥ n. Thus the
fewest gaps that rule out a hidden antipode satisfy n > (A²+1)/2.
More generally, for 0 < ε < 1, radius at most ε is attainable exactly
when n ≥ (A²+ε²)/(2ε). For A = 3, five gaps still allow every phase,
six exclude the antipode, and ten are necessary and sufficient to
bound the hidden displacement by a quarter turn.

[Lean](ObserverHolonomy.lean) verifies the twist speed identity,
the witness point and velocity algebra, the single-gap inequality,
the equal-spacing inequality and the inclusive full-circle boundary.
Differentiation, the spherical distance argument and the adaptive
concatenation are written proofs. [Tests](test_observer_holonomy.py)
check the path, nonuniform schedules and exact boundary cases.

## Continuous observation with bounded error

What if the public instrument reads the north pole N = (0,0,1)
**continuously**? Keep the horizontal motion rule and exact true
endpoints over N. Between them allow pointwise Euclidean error ε on
the public sphere, so ‖H(p(t))−N‖ ≤ ε. This is a worst-case error
model. It allows coherent cancellation throughout the experiment.
It does not model fresh independent noise.

Write x = VT/π and b = ε/2 with 0 ≤ ε ≤ 2. The exact largest attainable
principal phase magnitude, in units of π, is

    1 − √(1−x²)                         if x ≤ b,
    1 − √(1−b²) + (x−b)b/√(1−b²)       if x > b and xb < 1,
    1                                    if xb ≥ 1.

At the shared boundary x = b = 1 both applicable formulas give one.
Every smaller magnitude and either orientation are attainable. In
particular, for ε > 0, **a full circle of possible final phases first
appears at VT = 2π/ε**. At ε = 1/4 the threshold is 8π. Zero error
forces zero displacement regardless of observation time. These limits
do not commute. At every fixed positive tolerance, waiting long enough
admits all phases. At every fixed duration the uncertainty goes to zero
with the tolerance.

### Upper bound

Use coordinates p = (cos r exp(iα), sin r exp(iβ)). The chord
distance to N is 2 sin r. Let R be the largest radius attained.
Assume 0 < R < π/2. The case R = 0 is stationary, and allowing
R = π/2 reduces to the unrestricted gap bound. Horizontality gives

    cos²r α′ + sin²r β′ = 0,
    speed² = r′² + k²,     k = sin r cos r (α′−β′),
    α′ = tan r k.

The first phase has a continuous real lift because cos r stays positive.
At r = 0 the second phase need not be defined. The speed inequality
below still holds almost everywhere there since α′ = 0 and |r′| ≤ speed.

Set M = tan R. Cauchy–Schwarz gives

    |α′| + √(M²−tan²r) |r′| ≤ M speed.

The path starts at radius zero, reaches R and returns to zero. Integrating
the second term therefore costs at least

    2 ∫₀ᴿ √(M²−tan²r) dr = π(sec R−1).

Indeed tan r = M sin θ turns the integrand with its differential into
[(1+M²)/(1+M² sin²θ) − 1] dθ. Substituting tan θ in the first term
gives the stated value. Consequently the unwrapped phase magnitude
divided by π is at most 1 + x tan R − sec R. Its derivative in R is
(x−sin R)/cos²R. Maximizing over sin R ≤ b and capping the principal
magnitude at one gives the bound.

### Attainment

If x ≤ b, use the preceding single-gap path with sin R = x. Its second
coordinate has magnitude at most x. For b < x ≤ 1/b and 0 < b < 1,
use that path with sin R = b and insert a length π(x−b) at its midpoint.
Stay on the boundary and advance α and β at respective rates b/a and
−a/b per unit arclength, with a = √(1−b²). This is horizontal at unit
speed. Apply the two accumulated coordinate rotations separately to the
return half. The first phase gains π(x−b)b/a. The second coordinate
returns to zero, so its final phase is irrelevant. If x exceeds 1/b,
stop upon reaching the antipode. Shorter paths and conjugation realize
the rest of the arc. With b = 1 the unrestricted construction suffices.

[Lean](ObserverTube.lean) checks the chord identity, polar velocity
algebra, pointwise speed inequality, maximization bounds and antipode
criterion. Integration and the path construction are written arguments.
[Executable paths](observer_tube.py) and [tests](test_observer_tube.py)
check the joins, horizontal velocities, public deviations and endpoints.

## Fresh noise and the cost of detecting a half-turn

Replace the tracking error by independent Gaussian errors of standard
deviation σ per coordinate per reading. The observer knows the initial
state (1,0) and must distinguish rest from a horizontal path ending
at (−1,0). The path is fixed before any private draws. We assume
passive, instantaneous readings and allow independent repeats at a
chosen time. Count one vector or one height reading per query. Let
L = VT ≥ π and require both error probabilities ≤ 1/3.

| Available measurement | Minimum worst-case query count up to constant factors |
| --- | --- |
| All three public Hopf coordinates | L + σ²L² |
| Third coordinate alone | L + σ²L⁴ |

These orders hold uniformly in σ ≥ 0. The upper bounds use randomized
times chosen before the experiment. The lower bounds allow adaptive
queries. This is a binary test under an endpoint promise. It does not
reconstruct an arbitrary hidden trajectory.

### The displacement every half-turn must pay

Write D(t) = ‖H(p(t))−N‖ = 2|w(t)|. The tangent and horizontal
conditions together say conjugate(z) z′ + conjugate(w) w′ = 0.
Taking squared magnitudes and using unit norm gives
|z′| = |w| ‖p′‖. Since z must travel from 1 to −1,

    2 ≤ ∫ |z′| dt ≤ (V/2) ∫ D(t) dt.

Thus for a uniform time the mean of LD is at least 4. The height
deficit is exactly D²/2. A small lateral excursion therefore leaves
only a second-order signal in height.

### A schedule that covers short and sustained excursions

Use p = 1 for vector readings and p = 2 for height. For every j ≥ 0
with 2ʲ < 2L, draw 2ʲ independent uniform times at level τ = 2ʲ/L.
Sort all times before acquisition. At each time average

    m = max(1, ceil(32 σ² (j+1) log(128) / τ^(2p)))

fresh readings. Declare motion if any mean vector is farther than τ/2
from N, or for height if any mean deficit exceeds τ²/4.

For every D in [0,2], LD ≤ 1 + Σⱼ 2ʲ 1{D ≥ 2ʲ/L}. The expected number
of sampled times hitting their level is therefore at least three.
Independence bounds the probability of no hit by exp(−3).

For full readings a mean error of norm ≥ τ/2 requires a coordinate
error ≥ τ/(2√3). For height use error ≥ τ²/4. The Gaussian tail
bound gives at most 6·128^(−j−1) per batch in either case, zero for
σ = 0. Summing over levels and draws gives at most 6/126. Away from
these failures every hit triggers and rest never does. The total error
is below 1/3. Summing ceilings costs less than 4L extra readings and
Σⱼ (j+1)/2ʲ = 4 bounds the remaining cost by 128 log(128) σ² L^(2p).

**Distinct times.** Exact repeats can be replaced by sufficiently tight
clusters if there is no minimum spacing. The public map is 4-Lipschitz
on the unit sphere. Indeed each coordinate is a quadratic form with
symmetric matrix of norm one, giving a combined bound 2√3 < 4.
For each scheduled center choose distinct times within τ/(32V) of it
inside the observation interval. Every clean vector is within τ/8
of the central one. On a hit the clean mean remains at distance at least
7τ/8, and every height deficit is at least 49τ²/128. Using error margins
τ/4 and τ²/8 respectively and multiplying batch sizes by four preserves
the bounds up to constants. A cap on sampling rate is a separate constraint.

### Two independent obstructions

**Short burst.** Fit floor(L/π) disjoint time slots of duration π/V.
In one slot take the real semicircle (cos s,sin s) with s from 0 to π
at speed V, waiting elsewhere. This is horizontal. Couple to rest
with identical seeds and noise. Until the observer samples inside that
slot the transcripts agree. Averaged over slots a k-query null path
visits at most a fraction k/floor(L/π). A success gap of 1/3 therefore
requires order L readings even with no noise.

**Sustained small signal.** The preceding tube construction reaches
the antipode with D ≤ 2π/L throughout. Thus the mean shift has norm
at most M = 2π/L for vectors or M = 2π²/L² for height. For σ > 0,
under rest the likelihood ratio of a single reading with shift h is
exp(h·e/σ² − ‖h‖²/(2σ²)), where e is its centered noise. Squaring
and completing the Gaussian square gives expectation exp(‖h‖²/σ²).
This holds conditional on each history because both hypotheses apply
the same query policy. Iteration bounds the joint likelihood second
moment by exp(kM²/σ²). Cauchy–Schwarz bounds the probability difference
of any decision event by √(exp(kM²/σ²)−1). Thus the required gap costs
at least log(10/9) σ²/M² readings. Taking the larger lower bound gives
the stated orders.

[Lean](ObserverSurvey.lean) verifies the horizontal speed and height
identities, dyadic coverage and the weighted sum. The statistical bounds
are written proofs. The [simulator](observer_survey.py) draws Gaussian
batch means directly. [Tests](test_observer_survey.py) check the budget,
rest, a short semicircle and the long boundary path. Finite simulations
are checks of implementation only.

## One reading per clock tick

Keep the preceding half-turn test, noise standard deviation σ and
L = VT ≥ π. Require n observations at jT/n for j = 0,…,n−1. Adding
the final endpoint cannot help because both hypotheses have the same
known public endpoint and independent noise there. The following
orders count all scheduled observations. They are uniform in σ ≥ 0.

| Readout | Freely chosen clusters | Regular clock |
| --- | --- | --- |
| Three public coordinates | Θ(L + σ²L²) | Θ(L² + σ²L³) |
| Height alone | Θ(L + σ²L⁴) | Θ(L² + σ²L⁴) |

Thus with fixed positive noise and large L, a regular clock costs an
extra factor of order L for the vector sensor. The noise term for
height is unchanged. These results concern equal spacing, not every
instrument with a minimum separation between queries.

### Upper bound by averaging nearby readings

Divide the time interval into M = ceil(4L²) equal blocks with r clock
ticks per block. Let μⱼ be the mean **clean** vector displacement from
north over the ticks of block j. Within any block the public vectors
differ by at most 4L/M ≤ 1/L by the Lipschitz bound above. Thus the
continuous mean displacement magnitude, at least 4/L, implies the
average of ‖μⱼ‖ is at least 3/L. Write E for the average of ‖μⱼ‖².
Then E ≥ 9/L².

For vector data take r = max(1, ceil(8σ²L²√M)). Each noisy block
average has coordinate variance v = σ²/r. Average the squared norms
of the observed block displacements after subtracting 3v per block.
The resulting statistic has mean E and variance (6v²+4vE)/M by
expanding the square and using the Gaussian second and fourth moments.
Reject rest above 4/L². Since vL² ≤ 1/(8√M), Chebyshev gives both
errors below 1/3. In particular the signal variance grows only linearly
with E while the squared separation grows quadratically.

For height take r = max(1, ceil(8σ²L⁴)). The mean clean height deficit
over all ticks is at least E/2 by the chord identity and convexity.
Compare its noisy average to 4/L². The variance is at most 1/(8ML⁴)
and the smaller margin is 1/(2L²), so both errors are at most 1/(2M).

### Why a clock loses lateral information

Let m = floor(((L/π)²+1)/2), of order L². For any n ≤ m, put one
horizontal loop in each clock interval, advancing phase π/n per loop.
Their total length is π√(2n−1) ≤ L. Every clock reading then has
exactly the rest distribution. For height, the earlier sustained tube
bound also applies, proving the required lower bound.

For the additional vector cost suppose n > m and σ > 0. Use m equal
intervals, each carrying the single-gap witness with phase π/m at
constant speed, starting each lift where the last ended. Independently
in each interval choose whether to negate w. This preserves the endpoint
and horizontal motion and reverses the two lateral coordinates together.
The entire path is drawn before sampling. Its chord magnitude is
D = 2√(2m−1) |sin(πs)|/m at local interval fraction s. In particular
D² ≤ 8/m and the absolute height deficit is at most 4/m.

Let h be the sum of squared height deficits over all readings divided
by σ². Let aⱼ be the analogous sum of squared lateral norms in loop j.
Each loop gets at most ceil(n/m) ≤ 2n/m ticks. Hence

    h ≤ 16n/(σ²m²),      aⱼ ≤ 16n/(σ²m²).

For two fixed clean displacement arrays u and v the null expectation
of the product of their Gaussian likelihood ratios is exp(u·v/σ²),
by completing the square. Average over two independently signed paths.
Their relative signs are independent fair signs, so the second moment
of the mixture likelihood ratio is exactly

    exp(h) Πⱼ cosh(aⱼ) ≤ exp(16n/(σ²m²) + 128n²/(σ⁴m³)).

At n ≤ cσ²m^(3/2) for sufficiently small absolute c the bound is
strictly below 1+1/9. Cauchy–Schwarz then forbids a decision probability
gap of 1/3 between rest and this mixture. A detector working for every
fixed path would also work on the mixture. This proves the cubic term.

[Lean](ObserverCadence.lean) checks the sign symmetry, loop cost,
cosh inequality, block energy and scaled variance comparison. The
Gaussian likelihood argument and the geometric assembly are written
proofs. [Code](observer_cadence.py) computes the exact-design moment
formula numerically and implements both block tests. [Tests](test_observer_cadence.py)
compare the formula with exhaustive small sign mixtures, exercise
clock aliasing and replay rest and semicircle controls.
