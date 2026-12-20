# How much do infinitely many extra modes buy?

Keep the [observable moments](ECHO_MOMENTS.md) Mₘ = Σⱼ cⱼ xⱼᵐ⁺¹ with
xⱼ = qʲ, q = 1/25 and |cⱼ| ≤ 1. Allow every coefficient to vary. Ask for
the largest r such that **every** vector in [−r,r]ᵈ occurs as the first d
moments. This measures simultaneous independent variation in fixed units.

Write n = d−1. The exact radius is

    R(d) = q^(d(d−1)/2) / [(1−q^d) ∏_{i=0}^{d−2} (1+q^i)].

Lean proves the [upper bound](MomentWidth.lean) and
[attainability and corner uniqueness](MomentCube.lean) for every d ≥ 1.
At the alternating corner (+R, −R, +R, …), exactly one bounded history
produces these d moments. Every mode from index d−1 onward must equal +1.
This is an extremal result for exact moments under the amplitude cap.
A change to one very slow mode can alter the moments arbitrarily little.

| d | Only first d modes | All modes | Increase |
|---:|---:|---:|---:|
| 1 | 1 | 1.04167 | 4.17% |
| 2 | 0.0192 | 0.0200321 | 4.33% |
| 4 | 1.88430 × 10⁻⁹ | 1.96609 × 10⁻⁹ | 4.34% |
| 8 | 3.31467 × 10⁻⁴⁰ | 3.45854 × 10⁻⁴⁰ | 4.34% |

## Why the upper bound holds

Use Pₙ(X) = ∏ᵢ (xᵢ − X), with indices 0 ≤ i < n.
Weight the first d moments by its coefficients. This cancels the first n
oscillators. The remaining weights xⱼ Pₙ(xⱼ) are nonnegative. Their sum
is exact because

    Pₙ₊₁(xⱼ₊₁) − Pₙ₊₁(xⱼ) = (1−qⁿ⁺¹) xⱼ Pₙ(xⱼ).

Summing gives Pₙ₊₁(0)/(1−qⁿ⁺¹). All amplitudes equal to one saturate this
single linear bound. At the alternating corner Mₘ = (−1)ᵐ r the weighted
sum is r Pₙ(−1). Division yields R(d). Saturating the linear bound alone
does not prove that the whole cube is reachable.

## Construction in every dimension

Eliminate the first k modes using Pₖ for each k from 0 to n. This gives
a triangular set of equations. Row k has total nonnegative weight M(k)
and leading weight D(k) on mode k. The geometric spacing implies

    M(k+1) ≤ M(k)/24,      D(k) ≥ 23 M(k)/24.

The second inequality follows by bounding the product of the factors
1−qʲ from below. The absolute value of each transformed target is at
most M(n), by the sum of the absolute polynomial coefficients.

Set all modes from n onward to the same value to solve row n. Then work
backwards. At each k < n the target and the contribution from slower
modes are each at most M(k)/24 in magnitude. The required amplitude
therefore has magnitude at most 2/23. Changing mode k leaves all
previously solved rows intact. Inverting the triangular equations recovers
the requested moments. This construction includes d = 1.

## Why one corner determines everything

At the alternating corner, row n reaches its total weight. Every weight
from n onward is strictly positive, and each amplitude is at most one.
A single smaller amplitude would create a positive deficit that no other
mode could compensate. Hence all tail amplitudes equal one. Each earlier
amplitude is then forced by the corresponding triangular equation.

This does not give a general decoder from finitely many moments. For
example the all-zero moments can come from silence or from a small change
in mode n compensated by changes to the first n modes, using the
[invertible finite map](ECHO_MOMENTS.md). The corner proof uses the full
amplitude constraint. The moments themselves are features of the limiting
record, not individual samples.

## Independent rational checks

Give the entire tail j ≥ n one common amplitude fixed by that weighted
sum. Subtract its geometric contribution from the target and solve for
the first n amplitudes by Vandermonde inversion. This map is linear.
For each d through 25 the tests reconstruct the radius-scaled coordinate
vectors exactly and check that each amplitude row has absolute sum at
most one. This covers every point in the cube. Through d = 8 the tests
also reconstruct all 510 corners across the eight dimensions.

These results depend on the selected spectrum, amplitude bounds and
moment coordinates. A change of units changes the numerical radius.
The radius measures geometric range. Physical sensor precision is a separate question.

Run `sh atlas/check-moment-width.sh`, `sh atlas/check-moment-cube.sh` and
`sh atlas/check-tests.sh -p test_moment_corners.py`.
