# How much phase resolution survives noise?

In the [same-preparation experiment](PHASE_ECHO.md#one-retained-bit-changes-the-experiment),
add independent N(0,σ²) errors to X at each reading before any threshold,
including on replay. The errors are independent of the state. The data
are two phases modulo 2π. Use equal prior odds and measure advantage as
success probability minus 1/2. Put r² = Σ d_j² for angular residuals in
radians and assume 0 < r, σ ≤ 1/4.

**The best advantage has order min(1,r²/σ²), uniformly in the number of
controls.** One bit per reading achieves this order. Even keeping both
unquantised readings cannot improve the order. Constants differ, and
the sensor needs the scale of the proposed return and the noise level.

## Upper bound for any decision using the two phases

X is uniform independent of the drift D = Σ u_j and both errors, where
u_j = A(z_j+d_j)−A(z_j) and A(z) = arctan(√3 sin z). The first noisy
phase is therefore uniform independent of the error pair and D.
All discrimination is in the difference. Before wrapping, its densities
are g and E g(·−D), where g is Gaussian with variance 2σ².

The increments are independent and symmetric by the half-turn shift.
Hence E D = 0 and E D² = Σ E u_j² ≤ 3r² by the displacement bound.
Taylor expansion with integral remainder cancels the linear term and gives

    ‖E g(·−D) − g‖₁ ≤ (E D²/2) ‖g″‖₁ ≤ 3r²/(2σ²).

Indeed g″(x) = (x²/(4σ⁴)−1/(2σ²))g(x), so the triangle inequality gives
‖g″‖₁ ≤ 1/σ². Wrapping cannot increase total variation. Advantage is at
most a quarter of the L¹ distance, giving min(1/2, 3r²/(8σ²)).

## A repeated binary sensor

Take sign(sin(BX)) on each noisy phase for positive integer B. Report
motion if the bits differ. Its advantage is

    (2/π²) Σ_{k positive odd} exp(−(kBσ)²) (1−E cos(kBD))/k².

To derive this, the square wave has sine coefficients 4/(πk) for odd k
by direct integration. Averaging the product of two shifted readings
over uniform X halves each squared coefficient and removes cross terms.
The two independent errors contribute the Gaussian difference factor.
Advantage is one quarter of the replay correlation minus one quarter
of the motion correlation. The correlation series converges absolutely.
All summands are nonnegative. This also bounds advantage by
exp(−(Bσ)²)/2, so increasing resolution indefinitely loses the signal.

Set M = max(r,σ), B = floor(1/(2M)). Then 1/(4M) ≤ B ≤ 1/(2M).
For each j the midpoint integral in the noiseless argument applies
since |d_j|/2 ≤ 1/8 and cos(1/8) > 0.99. Hence E u_j² ≥ (E|u_j|)²
≥ 0.4 d_j². Also |Bu_j| ≤ √3/2. With c_j = E cos(Bu_j) and
w_j = B²d_j² this gives

    c_j ≥ 0,     1−c_j ≥ E(Bu_j)²/4 ≥ w_j/10,     Σ w_j ≤ 1/4.

Independence and symmetry give E cos(BD) = Π c_j. For partial sums S
of the weights, inductively Π c_j ≤ 1−S/20. Multiplication by the next
factor loses at least (1−S/20)w/10 from this upper envelope, enough
for the next step since S ≤ 1. Keeping only k = 1 now gives advantage

    ≥ exp(−1/4)/(160π²) · min(1,r²/σ²).

The sum-of-squares scale replaces the earlier sum-of-absolute-errors
bound under these independent uniform controls. There is no claim for
correlated increments, common measurement errors or access to a history.

## Example at 1783 turns

Estimated success percentages from [quadrature](test_echo_noise.py)
for the same log 2, log 3, log 5 example. B counts positive intervals
in X. At σ = 0.05 increasing B from 20 to 40 loses most of the advantage.

| σ (rad) | B = 5 | 10 | 20 | 40 | 100 |
|---|---:|---:|---:|---:|---:|
| 0.01 | 53.29 | 56.57 | 63.12 | 65.00 | 56.99 |
| 0.05 | 51.65 | 53.29 | 54.40 | 50.31 | 50.00 |
| 0.10 | 50.92 | 51.46 | 50.22 | 50.00 | 50.00 |

Values shown as 50.00 are rounded. The tests compare the series with
a direct integration of flip probabilities and vary the control count
from 1 to 256. The distributional and Fourier steps are paper proofs.

[Lean](PhaseEcho.lean) checks the local cosine estimate in `localLoss`
and the finite product bound in `collectiveLoss`, conditional on the
factor bounds above. It also checks the displacement estimate.

[Four-wise independence and a counterexample](ECHO_TRIPLES.md) identify
which parts survive dependence between the initial phases.
