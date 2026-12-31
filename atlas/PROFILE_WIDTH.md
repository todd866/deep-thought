# Can a singular flow fit in a model of fixed dimension?

[Lean lemmas](ProfileWidth.lean) · [Reproduce](#reproduce) · [The viscosity question](VISCOSITY_EDGE.md)

Train a model on the entire approach to a singularity, including the
answer it will eventually have to give. Allow its encoder unlimited
computation. Can it reproduce each snapshot using the same small set of
spatial patterns?

**For the velocity gradient, every fixed finite set of patterns eventually
loses essentially the entire signal.** The conclusion extends to continuous
nonlinear decoders on compact state spaces, with a qualification about
the zero prediction below. Yet for the proposed Alpöge–Buckmaster flow
the velocity itself approaches a limit in kinetic-energy norm.

A singularity can make one measurement increasingly expensive to store
while another measurement of the same fluid settles down.

## A result independent of the blow-up mechanism

Take a smooth finite-energy flow on ℝ³ or a fixed periodic box up to
T, with bounded ‖u(t)‖₂ and ‖∇u(t)‖₂ → ∞. Use the real Hilbert space
of square-integrable matrix fields. Remove amplitude by writing

    f(t) = ∇u(t) / ‖∇u(t)‖₂.

For any smooth compactly supported test matrix A (periodic in the box),

    |⟨f(t), A⟩| ≤ ‖u(t)‖₂ ‖div A‖₂ / ‖∇u(t)‖₂ → 0.

Density and ‖f‖₂ = 1 give weak convergence to zero. The best error
from any one fixed finite-dimensional linear space therefore tends to
one. This applies equally to Fourier, wavelet and learned bases.

There is a stronger implication. For any fixed compact set K of
possible decoded fields the inner products tend to zero uniformly on K,
by a finite net. Thus

    dist(f(t), K)² → 1 + min_{v ∈ K} ‖v‖₂².

Here K is nonempty. A compact decoder image containing zero does as
well asymptotically as returning zero. If it excludes zero, it does
worse. This includes every continuous decoder on a closed bounded
finite-dimensional latent ball. A single unbounded real coordinate or
a decoder varying with time evades this conclusion.

## How fast does the representation cost grow?

For rates assume [Alpöge and Buckmaster, Theorem 1.1, equation (1.6)](https://github.com/tristanbuckmaster/navier-stokes/blob/main/paper/finite-time-blow-up-navier-stokes.pdf).
We use their **whole-space** solution, with viscosity and singular time
one, and the profile bounds in (1.3). The underlying profile is an
explicit hypothesis here. The [authors' release](https://github.com/tristanbuckmaster/navier-stokes)
describes the numerical certificate and interval calculation outside the
repository. The [formal statement guide](https://github.com/tristanbuckmaster/navier-stokes/blob/main/lean/README.md)
explains the difference between breakdown and profile convergence.

Let ℓ = √(1−t) be the core length. Start at a fixed sufficiently late
time with scale ℓ₀, and include **all** snapshots down to scale
ℓ₀ 2^(−B), B a positive integer. Keep a fixed L² error 0 < ε < 1 on
the unit fields f. Consider either one trajectory centred at the origin
or all its fixed spatial translates with centres in a unit cube.
Translations are whole solutions of the same equation. The second task
requires one decoder for all of them. The centre and time are not given
to the decoder as free side information.

| Smallest resource sufficient for the whole family | Known centre | Centre anywhere in a cube |
|---|---:|---:|
| Dimension of one linear reconstruction space | Θ(B) | Θ(8^B) |
| Number of entries in a list of possible reconstructions | Θ(B) | Θ(8^B) |
| Fixed-length bits to select one entry | log₂ B + O(1) | 3B + O(1) |
| Dimension of a unit latent ball with a 4-Lipschitz decoder | Θ(log(1+B)) | Θ(B) |

For instance, ten more halvings add about thirty bits of location cost
in the second task, up to bounded terms. The implied constants can depend
on ε, the starting scale and the solution. The results concern a single
snapshot selected from the family. They do not charge for storing the
decoder or measure the time needed to forecast a snapshot.

### Count the halvings using the flow itself

One does not need the value of T to mark progress. Set z(t) = ‖∇u(t)‖₂²
and retain the largest z seen since the start. Count a tick each time
this record reaches twice its last threshold, starting at z(t₀) > 0.
By (1.6), c/ℓ ≤ z(t) ≤ C/ℓ. Since ℓ decreases, the running maximum
obeys the same two bounds. The number of ticks at the end of the window
is B + O(1). The same table holds with the tick count in place of B.
This device presupposes ordered observations and a memory of its
threshold. Its construction supplies neither a microscopic clock nor a
continuation through T.

## Proof of the table

### A geometric estimate common to both tasks

With s = log(1/(1−t)) let Gₛ = ∇W(s,·)/‖∇W(s,·)‖₂. The profile is
periodic up to an isometry. Its gradients have uniform square-integrable
decay, and their norms are bounded below by a positive constant. Thus
the Gₛ have compact closure in L² by continuity over one period and
compactness of the rotation and reflection group. Normalising (1.6)
gives, for centre a,

    f(t,x−a) = ℓ^(−3/2) Gₛ((x−a)/ℓ) + o(1) in L²,

uniformly in a. Indeed the unnormalised error divided by the profile
norm is O((1−t)^κ), and normalisation incurs at most twice this error.

Pick η > 0 small enough that ε + η < 1. By compactness there are
0 < r < R so that every Gₛ has arbitrarily small L² tail both inside
radius r and outside radius R. For a direct proof, truncate a finite
net and apply the triangle inequality. Thus each sufficiently late f
is within η of a **unit** field supported in

    rℓ < |x−a| < Rℓ.

Normalise after truncation, choosing both tails and the initial
approximation small enough to cover this step.

With a fixed centre, choose every Jth halving with R 2^(−J) < r.
The annuli are disjoint. This gives n ≥ c B snapshots near orthogonal
unit fields, after omitting a fixed initial segment. For a movable
centre, use the last scale and a grid with spacing 3Rℓ. The disjoint
balls give n ≥ c′ 8^B such snapshots.

### Why learning the basis cannot remove this cost

Suppose a d-dimensional space approximates those snapshots to ε.
Its orthogonal projection P then approximates each of the orthonormal
witnesses hᵢ to ε + η. Pythagoras and Bessel's inequality give

    n [1 − (ε+η)²] ≤ Σᵢ ‖P hᵢ‖² ≤ d.

This lower bound holds for arbitrary coefficients, even ones chosen
using future information. A finite list of reconstructions spans at
most as many dimensions as it has entries. It inherits the same bound.
The argument works for every ε < 1.

### Matching upper bounds

For one interval of scales [λ/2,λ], rescale lengths by λ. The normalised
profiles have compact closure even after the remaining dilations by
factors in [1/2,1] and translations in a fixed bounded box. These actions
are strongly continuous in L². A finite net therefore covers this
interval to error ε/2 with unit vectors. For late enough intervals the
profile approximation costs at most the other ε/2. Any earlier compact
time interval and bounded closed set of centres have a finite cover by
continuity, with fixed cost.

For a known centre the same net size suffices on each of B intervals.
For the cube use O(λ⁻³) boxes of side λ and translate the net to each box.
The sum over scales is O(8^B). Spanning the resulting lists gives the
linear upper bounds. Taking binary logarithms with rounding gives the
bit costs.

### What changes for a nonlinear model?

Allow an arbitrary encoder and a decoder D from the Euclidean unit
ball of dimension d with Lipschitz constant at most L. At radius ρ the
ball admits a net of at most (1+2/ρ)^d points, by packing disjoint balls
of radius ρ/2 about a maximal separated set. Decoding that net increases
the error by at most Lρ. Take ρ = (1−ε)/(2L) for L > 0. The list lower
bound at error (1+ε)/2 implies

    (1 + 4L/(1−ε))^d ≥ cε M,      M = B or 8^B.

Consequently a fixed dimension forces increasing sensitivity. This
tradeoff also explains how an exact real coordinate can hide the cost.

Conversely a maximal 1/2-separated subset of the unit ball has at least
2^d points by the volume of the covering half-balls. Assign one centre
vᵢ to each unit reconstruction gᵢ in the list above. In the ball of
radius 1/4 around vᵢ output

    D(v) = (1 − 4‖v−vᵢ‖) gᵢ,

and output zero elsewhere. These interiors are disjoint. In different
balls the sum of the two weights is at most four times the distance
between the inputs by the triangle inequality. Within one ball or
against a zero output the same bound follows directly. Hence a
4-Lipschitz decoder attains the list error with logarithmic dimension.
This construction can store a large table. It makes no continuity
assumption about the encoder.

## A control on the very same solution

The velocity u has a strong L² limit. Here is a short proof for the
whole-space solution, using absolute velocity error in fixed units.

Write D(t) = ‖Δu(t)‖₂². The unforced enstrophy estimate
z′ + D ≤ C z³ follows by testing against −Δu and using the Sobolev
and interpolation inequalities. On a time interval with remaining time
between h/2 and h, (1.6) gives z ≤ C h^(−1/2), so

    ∫ D ≤ C h^(−1/2),       ∫ z ≤ C h^(1/2).

Use the pressure-free projection onto divergence-free fields in L².
The Sobolev estimate ‖u·∇u‖₂ ≤ C z^(3/4) D^(1/4) and Hölder give

    ∫ ‖∂ₜu‖₂ ≤ h^(1/2) (∫D)^(1/2) + C (∫z)^(3/4) (∫D)^(1/4)
             ≤ C′ h^(1/4).

The dyadic sum converges. Thus ‖u(t)−u(1)‖₂ ≤ C(1−t)^(1/4) for the
limiting field u(1). This says nothing about a smooth extension.
The velocity snapshots, including all translations in the cube, have
compact closure. At fixed absolute error one finite list suffices
independently of B. In contrast, the gradient cost above survives
even after its diverging amplitude has been divided out.

## How much history can a common profile hide?

There is a converse question. Take many solutions with the **same**
collapse time, location and asymptotic profile. Can their velocities
retain different, recoverable records right up to the singular time?

Under the whole-space profile hypothesis, yes. Fix any tolerance
0 < α < 1/4. For every m we can encode the Euclidean unit ball in
m coordinates in smooth compactly supported data. All the resulting
solutions have uniformly bounded energy, independent of m. One linear
readout of norm one recovers the message to Euclidean error at most α
at **every** time before one and in the limiting velocity. Meanwhile
the diameter of their normalised gradient fields tends to zero.
The occupied region grows with m. This is a storage result with a
prepared input.

**Construction.** Use [Proposition 2.1 and Lemma 2.3](https://github.com/tristanbuckmaster/navier-stokes/blob/main/paper/finite-time-blow-up-navier-stokes.pdf#page=11).
They allow each datum w within ε₀ of W(0) in the homogeneous H¹ norm
to be corrected by an element γ of a fixed finite-dimensional space E
of smooth compactly supported divergence-free fields. The estimates in
(2.5) are uniform with 0 < κ < 1/4. Choose a fixed smooth compactly supported solenoidal
base w₀ within ε₀/2, by the solenoidal cutoff approximation in Lemma 5.1.
The supports of a basis of E and of w₀ fit inside one ball.

Choose a smooth solenoidal bump b of unit L² norm supported in the unit
ball. Place m disjoint copies outside that common ball, at a scale R
chosen below. Set

    bⱼ(x) = R^(−3/2) b((x−aⱼ)/R),     Φv = Σⱼ vⱼ bⱼ.

Then Φ is an isometry into L². For every ‖v‖₂ ≤ 1, disjointness gives

    ‖∇Φv‖₂ ≤ C/R,     ‖ΔΦv‖₂ ≤ C/R²,     ‖∇Φv‖∞ ≤ C/R^(5/2).

Take R large enough that w = w₀ + Φv meets the ε₀ condition. Choose
one of the permitted corrections γ for each v. No continuity of this
choice is required. The bound in (2.5) at zero controls ‖∇(w+γ)‖₂,
so ‖∇γ‖₂ is uniformly bounded. Norm equivalence on E bounds ‖γ‖₂.
The energy inequality gives ‖uᵥ(t)‖₂ ≤ U for a bound independent of
v, m and all sufficiently large R.

**Reading the record.** The adjoint Φ* takes the m inner products with
the bumps. By disjoint support Φ*uᵥ(0) = v. For any unit vector a, test
the equation against Φa. There is no pressure term, and integration by
parts gives

    |d/dt ⟨uᵥ, Φa⟩| ≤ U ‖ΔΦa‖₂ + U² ‖∇Φa‖∞
                     ≤ C (U/R² + U²/R^(5/2)).

Integrate over at most one unit of time and take the supremum over a.
Increasing R once, independently of m, gives ‖Φ*uᵥ(t) − v‖₂ ≤ α.
The velocity limit preserves the estimate. The normalised gradients,
on the other hand, are all within O((1−t)^κ) of the same unit field
at time t by (2.5).

This also forces a dimension bound at any one time. For any velocity
reconstruction space of dimension less than m, its readout under Φ*
misses a unit vector v orthogonal to that image. The corresponding
velocity has distance at least 1−α from the space. There is no conflict
with compactness for one trajectory. This family ranges over many
preparations on an unbounded domain.

The error bound is joint. Only messages separated by more than 2α
are guaranteed distinguishable. At large m a fixed error in each
sensor can overwhelm this joint tolerance. The calculation stores
the record in broad, slow, distant motion that could also persist in
a regular flow.
It neither generates the message from the collapse nor establishes
that it affects the core after breakdown. It shows precisely why a
universal-looking core can be an incomplete account of the whole fluid.

## Interpretation and checks

The same concentrating shape can produce all these different costs.
With a freely supplied centre and scale, a finite list of rescaled
shapes already suffices. Even a single scalar time parameter can index
the known solution if unbounded sensitivity is allowed. The result
concerns representational dimension, without implying an increasing
number of dynamically independent causes, typicality in turbulence or
a physical transition to a molecular regime.

For background see [Lipschitz widths](https://arxiv.org/abs/2111.01341)
and [shifted proper orthogonal decomposition](https://arxiv.org/abs/1512.01985).
The estimates here are an application of approximation ideas to a
conditional profile. No priority claim is made.

## Reproduce

    sh atlas/check-profile-width.sh /path/to/mathlib4

[ProfileWidth.lean](ProfileWidth.lean) checks eight declarations against
Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
They cover the Hilbert space capture and trace estimates, the finite
decoder obstruction, the list span, latent net transfer and its budget,
the two-snapshot obstruction, and the octave identity. The PDE analysis,
profile existence, compactness, covering constructions, distant memory
argument and asymptotic conclusions are outside the Lean check.
