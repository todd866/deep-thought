# What a collective trace remembers

Consider a nonempty finite population with a_i'' = −C sin a_i,
C = 1 + mean cos a_i, and all a_i(0) = 0. Write z_i = a_i'(0)².
The exact C trace on any interval [0, ε] with ε > 0 determines precisely
the empirical probability distribution of z. Signs and common replication
remain invisible. The least compatible population size is the least common
multiple of the denominators of the reduced atom masses.

## From derivatives to moments

Set u = cos a, w = (a')² for each individual. Differentiation gives

    u'' = C(1−u²) − wu,      w' = 2Cu'.

All derivatives exist by smoothness of the finite vector field. Reflection
a(t) ↦ −a(−t) preserves the initial data, hence u,w,C are even by uniqueness.
Use U_k, W_k, c_k for derivatives of order 2k at zero, without factorial
division. Start with U_0 = 1, W_0 = z, c_0 = 2. Leibniz gives

    R_k = [k=0] − Σ_j binom(2k,2j) U_j U_(k−j)
    U_(k+1) = Σ_j binom(2k,2j) (c_j R_(k−j) − W_j U_(k−j))
    c_(k+1) = mean U_(k+1)
    W_(k+1) = 2 Σ_j binom(2k+1,2j) c_j U_(k+1−j)

Each sum runs from j = 0 through k. Treat prior c values as shared scalars.
By induction R_k has degree at most k in z, as does W_k for k ≥ 1.
Only −W_0 U_k contributes degree k+1 to U_(k+1). Thus U_k has leading
term (−1)^k z^k and its coefficients for k ≥ 1 use only c_0 through c_(k−1).
Averaging gives an invertible triangular relation between the first K
moments and derivatives through order 2K. In particular c_1 = −m_1 and
c_2 = m_2 + 8m_1. No convergence of a Taylor series is needed.

On the union of the two supports with s points, moments 0 through s−1
determine the masses. Multiplying the signed difference by (z−a) removes
one support point a while preserving one fewer vanishing moment. Induct,
then recover the mass at a by total mass. Conversely replicate both
populations to a common size, pair equal z values and reflect signs.
The lifted initial data agree, so uniqueness and replication give identical
traces. Acceleration is bounded by 2, allowing global continuation.

## Sharp finite threshold

With at most d distinct speeds on each side, order 4d−2 suffices because
moment zero is already known. For d ≥ 2 even fixing mean z = 4 cannot
improve this worst case. Set m = 2d−1 and take z_j = 8j/m for j = 0,…,m.
Use binom(m,j) copies, separating even and odd j into two populations.
Each has 2^(m−1) members and d atoms. The alternating sum is up to sign
the mth forward difference, vanishing on lower degrees and nonzero on
degree m. The common mean is 4 by binomial symmetry. Thus the first
distinguishing derivative has order 2m.

For d = 2 the squared speeds are (0,16/3,16/3,16/3) and (8/3,8/3,8/3,8).
Their sixth derivatives differ by 256/9. Earlier derivatives cannot tell
whether a stationary oscillator exists.

If only one side is known to have d atoms, moments through 2d still suffice.
The expected square of the monic polynomial vanishing on those atoms
is zero on both sides, forcing the second support into the first.
For known equal size N, N moments suffice by Newton's identities.

## Verification boundary

SpeedMoments.lean proves the two differential identities and the finite
signed-mass identification theorem assuming triangular observations.
The all-order induction, uniqueness argument and sharp threshold above
are paper proofs. test_speed_moments.py checks exact arithmetic against
an independent signed-velocity recurrence and tests the sharp examples
for d = 2,…,7. Exact derivatives are an idealisation. No stability under
noise, arbitrary initial phases or physical clock interpretation follows.

## Disjoint speed laws can give uniformly close records

The same sharpness examples have total variation distance one, yet
their entire traces converge to each other on every fixed time window.
Choose all velocities nonnegative. Take J binomial with m−1 fair trials.
Pair the even and odd indices among J and J+1. Pascal's identity gives
exactly the two required marginals. Their mean absolute speed gap satisfies

    δ ≤ √(8/m) E[1/√(J+1)] ≤ √((8/m) E[1/(J+1)]) < 4/m,

since summing the binomial coefficients gives E[1/(J+1)] =
(2−2^(1−m))/m. Carry these pairings along the two flows. Write D(t) for
the mean absolute paired angular gap on real lifts. Cosine is 1-Lipschitz,
so |ΔC| ≤ D. Since |C| ≤ 2 and sine is 1-Lipschitz, the mean absolute
acceleration gap is at most 3D. Twice integrating yields

    D(t) ≤ δt + 3 ∫₀ᵗ (t−s) D(s) ds
         ≤ δ sinh(√3 t)/√3.

Iterating the first inequality gives the odd series in the second.
The remainder after r iterations is bounded by sup D on [0,t] times
3^r t^(2r)/(2r)!, which tends to zero. Thus any fixed positive uniform
error tolerance on any fixed finite window admits a common record
(the midpoint trace) for two disjoint laws at sufficiently large m.
This rules out uniform recovery in total variation across unbounded
support counts. The paired speeds themselves are close, so the same
example gives no such obstruction in Wasserstein distance.
