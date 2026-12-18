# A second round strictly lowers the contrast ceiling

Use the [private phase experiment](PRIVATE_PHASE.md) with measurable
updates. Contrast is averaged over fresh private draws and the test
angle, separately for every fixed input history. Persistent information
passes only through the finite register. Let sinc(x) = sin(x)/x.

At minimum width W = 2d+1, any common contrast fraction α satisfies

    α ≤ sinc(π/W)^(m−1) / (2d).

This improves the [simplex ceiling](PHASE_CEILING.md) strictly for
m > 1. It permits arbitrary state-dependent transitions and even
simultaneous inputs within each round. For one channel, three states
and two rounds the upper bound is about 0.41350. The construction
below gives 0.25. The [triangle argument](TRIANGLE_BARRIER.md) sharpens
the two-round upper bound to 0.25 without symmetry.

## Average the suffix while retaining the first-round constraint

Keep every possible first input vector. Average the remaining m−1
vectors independently and uniformly. This is a proof device, since
the guarantee already holds separately for each history. After
round one, each register state has a vector of effective decoder
coefficients. For channel j average its terminal complex coefficient
after multiplying by the conjugate phasor of the remaining j inputs.
This makes the resulting score a projection against the first phase.
The suffix law depends on the prefix only through that state.

One step of the backward recursion has the form

    z(s) = E[exp(−iθⱼ) z_next(S') | s].

If all next coefficients have modulus at most R, then
|z(s)| ≤ R sinc(π/W). Indeed, project onto the direction of z(s).
For each θⱼ the selected projection cannot exceed the largest
projection among the W candidates, even with random selection and
access to the other angles. Partition the circle by a maximising
candidate, breaking ties by index. A piece of length ℓ contributes
at most 2R sin(ℓ/2) before normalisation. For a fixed candidate,
replacing its piece by a centred arc of equal length can only increase
the cosine integral. Sum and use concavity of sin on [0,π], padding
with empty pieces, then divide by 2π. This is the same contraction
as in the [stream bound](STREAM_READER.md).

Terminal coefficients have modulus at most one. Divide all effective
first-round coefficients by sinc(π/W)^(m−1) and apply the simplex
argument to the still arbitrary first phases. This gives the claim.
Sharpness of the single-step contraction alone does not imply
simultaneous equality in the simplex argument.

## An exact law under cyclic shifts

Now take one channel and W ≥ 3. Start at zero in the cyclic group
of order W. Each update adds a random shift whose law depends on
the input angle and round only, with independent fresh draws.
The terminal decoder uses the usual sign of the cosine at the grid
phase plus test angle. For this class the optimal uniform fraction is

    cos(π/W)^m.

Write ω = exp(2πi/W). For round k let

    zₖ(θ) = exp(−iθ) E[ω^shift | θ].

Independence gives normalised score Re ∏ₖ zₖ(θₖ). If it is at least α
for all angle tuples, it is still at least α after replacing each
factor independently by any point of its closed convex hull. This
follows by real multilinearity and continuity.

Each hull contains a point of modulus at most c = cos(π/W). For
any unit direction v choose θ so the rotated grid has an edge normal
pointing along v. Every vertex then has projection at most c along v,
and so does zₖ(θ). If the point u of the hull nearest zero had modulus
greater than c, every point of the hull would project to at least
|u| along u/|u| by convexity, a contradiction. Take one such small
point per factor to obtain α ≤ c^m.

The [adjacent-bin chord rule](PRIVATE_PHASE.md) attains this value.
It keeps each corrected expectation real and at least c, with equality
at bin midpoints. A nearest-bin rule instead can accumulate signed error
and yield negative contrast after just two rounds on three states.

State-dependent shift laws or other terminal decoder geometries need
not factor this way. For three states the [area proof](PHASE_AREA.md) now gives the same
optimum without symmetry at every horizon.

[Lean](SuffixLoss.lean) verifies strict sinc loss and the product bound
from directional witnesses, including the nearest-point argument and
convexification. The support integral, backward recursion, cyclic
factorisation and the grid edge witness remain analytic.
[Tests](test_suffix_loss.py) compare [full register propagation](suffix_loss.py)
with the exact formula and check the support integral numerically.
