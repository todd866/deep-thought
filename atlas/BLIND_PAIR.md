# Every proper subsystem passes, the joint measurement fails

In the [phase measurement model](ADAPTIVE_PHASE.md), a probability law
passes if averaging against it maps joint H¹ fields to spatial L³ with
a finite uniform operator bound. Equivalently its squared Fourier mass
inside radius R is O(R). The tests below apply to full laws, even if
an observer knows them exactly. Sampling error is not required.

## A sufficient certificate

If any one marginal dropping a single phase has an L² density f, the
full law passes. For each fixed Fourier index j in the missing phase,
weight the joint law by that character and project. The resulting
complex measure has density bounded in absolute value by f, since the
character has modulus one. Parseval bounds the sum of squared Fourier
coefficients on that slice by ‖f‖₂². At most 2⌊R⌋+1 slices intersect
the ball. A family with uniformly bounded certificates therefore works
even under adaptive choice. This condition suffices without being
necessary. Passing the marginal's own O(R) test is a weaker check.

## A rotation-invariant counterexample

Fix d ≥ 3 and n = d−1. Let a have n entries equal to one and last entry
−n. Let b start with 1,2,4,…,2^(n−1) and end with −(2^n−1).
Both sum to zero. All ratios bᵢ/aᵢ are distinct. The final ratio cannot
equal 2^j for j ≥ 1 by parity, and exceeds one. Hence every two columns
of the matrix with rows a,b are independent.

On the d-torus with normalised volume put

    F_N(t) = |Σ_{j=0}^{N−1} exp(2πijt)|²/N,
    P_N(θ) = F_N(a·θ) F_N(b·θ).

These are nonnegative and P_N is invariant under adding a common phase.
Expanding the squares gives distinct frequencies pa+qb for |p|,|q| < N
with coefficients (1−|p|/N)(1−|q|/N). The constant is one. Omitting
any two coordinates retains only frequencies zero on both, hence only
the constant. Every marginal of size at most d−2 is exactly uniform.
Every marginal of size d−1 passes by the certificate above with f = 1.
In particular for four oscillators every pair is independent and
uniform, and every triple passes with the same bound.

## One law arbitrarily close to uniform

Choose 0 < δ < 1. For m = 2,4,8,… put weight δ/m on P_{2m⁴} and
the remaining 1−δ on uniform volume. This defines a single absolutely
continuous probability law. Its total variation distance from uniform
is at most δ. It even has relative entropy at most
δ Σₘ log(4m⁸)/m by convexity and P_N ≤ N². All marginal conclusions
survive the mixture.

Write D = |a|+|b|. For each m the m⁸ distinct frequencies with
1 ≤ p,q ≤ m⁴ lie inside radius Dm⁴. Each coefficient is at least
δ/(4m) because all other terms contribute nonnegatively. Squared
Fourier mass divided by radius is therefore at least δ²m²/(16D).
It is unbounded. The [necessity construction](FOLD_READOUT.md) gives
smooth test fields of bounded joint H¹ with unbounded recorded L³
across the sequence. Each finite truncation, returning unused weight
to uniform volume, has a smooth density and finite gain. There is no
common bound as resolution grows.

The loss is in coherent high frequencies. The example does not imply
that a realised trajectory blows up. A useful diagnostic is to compute
the squared density norms of projections that drop one coordinate
over increasing resolution, alongside each projection's own gain test.
A growing density norm removes the certificate. To prove failure here
we needed the joint spectral lower bound as well.

[BlindPair.lean](BlindPair.lean) checks two-coordinate elimination,
frequency separation, the coefficient bound and growth arithmetic.
[Exact tests](test_blind_pair.py) enumerate dimensions 3 through 13
and independently sum the finite quadrant weights. The infinite mixture
and continuum arguments are on paper.
