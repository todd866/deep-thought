# A finite record suffices for approximate recovery under a speed cap

Consider the common zero-angle launch from [Speed moments](SPEED_MOMENTS.md).
Suppose every initial absolute speed X is at most a known B > 0. For any
positive observation window and target W₂ error, finitely many gain samples
at sufficiently high but finite precision suffice, uniformly over population
size. The target is the empirical law of X. Signs and multiplicities up to
replication remain hidden. No energy constraint is required.

## The reconstruction

For K ≥ 1 set p = (X/B)². Given p, draw J binomial with K trials and
success probability p. The ideal discrete approximation places weight

    b_j = binom(K,j) Σ_{l=0}^{K−j} (−1)^l binom(K−j,l) E[p^(j+l)]

at B√(j/K). This follows by expanding (1−p)^(K−j). At p = 0 the
approximation is exact. Otherwise the conditional mean squared error
divided by B² is at most E[(J/K−p)² | p]/p = (1−p)/K by factoring
the difference of squares. The resulting W₂ error is at most B/√K.

Replace the moments by estimates with moment zero exactly one. The raw
weights a sum to one by the binomial identity. Clip negatives to zero
and divide by the resulting total S ≥ 1. Clipping decreases L1 error by
S−1 and normalisation moves mass S−1 in L1, so total variation error
from b is at most τ = min(1, Σ_j |a_j−b_j|/2). A common moment error δ
gives τ ≤ 3^K δ/2 by summing absolute coefficients. Matching common
mass and transporting the remainder at most B gives the final guarantee

    W₂ ≤ B (1/√K + √τ).

For example, given a uniform absolute moment error 0 < δ ≤ 1/9,
take K = floor(log₃(1/δ)/2). Then τ ≤ √δ/2. This logarithmic choice
is sufficient for this algorithm. No matching lower bound is claimed.
The factor 1/2 in τ uses total variation equal to half the L1 distance
between probability vectors. Indeed the clipped vector divided by S
differs from the clipped vector by (1−1/S)S = S−1 in L1.

The output is an approximate distribution and need not satisfy an
additional exact energy constraint. The bound concerns speed distance.
It does not guarantee recovery of which exact speeds occur.

## From samples to moments

Take 2K+1 samples at 0,h,…,2Kh with error at most ε each. Put
L = 2+B+4Kh. On this interval all derivatives of order r of sin a,
cos a, velocity and C have absolute value at most r! L^(r+1). At order
zero use the acceleration bound 2. For the induction differentiate the
three products v cos a, −v sin a, −C sin a. Each Leibniz sum of order r
has r+1 terms bounded by r! L^(r+2) apiece. Positive derivatives of C
are averages of cosine derivatives.

For even r = 2,…,2K divide the rth forward difference by h^r. Its error
as an estimate of C^(r)(0) is at most

    2^r ε/h^r + r h (r+1)! L^(r+2).

The exact difference quotient averages the derivative at sums of r
increments in [0,h] by repeated integration. The second term bounds
variation over that interval. Use C(0) = 2 exactly. Invert the triangular
recurrence in [Speed moments](SPEED_MOMENTS.md), subtracting lower terms
and multiplying by the diagonal sign. Divide moment j by B^(2j).

For fixed K choose ε ≤ h^(2K+1) and send h to zero. Every derivative
error tends uniformly to zero. The inverse uses finitely many polynomial
operations on uniformly bounded inputs at fixed B,K, so all moment errors
vanish uniformly too. Choose K first to control grid error, then h to
control τ and fit the window. Rounding a bounded gain to that precision
needs finitely many bits. Grid positions and weights can be encoded by
indices and rationals for rational design parameters.

## Checks and limits

[Implementation](bounded_readout.py) uses rational midpoint-radius
arithmetic and returns weights and a certified upper bound on τ. Supply
exact rational samples, step, error and cap, with any acquisition and
rounding error included. [Tests](test_bounded_readout.py) compare against
independent signed dynamics through derivative order 16. The noisy test
uses K = 4 and h = 10⁻²⁵ with a Taylor remainder allowance. This is a
conservative existence argument, with no claim of efficient sampling.

[Lean](BoundedReadout.lean) checks the squared-error inequality, its
weighted version given a variance bound, and the clipping inequality.
The derivative bounds, binomial construction and overall guarantee are
paper arguments. Compare [unbounded speeds](SPARSE_INFORMATION.md),
where fixed mean energy alone permits a nonvanishing worst-case error.
