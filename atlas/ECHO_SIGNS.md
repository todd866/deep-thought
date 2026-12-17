# A fixed preparation cannot hide most signed returns

In the [unequal-advance experiment](ECHO_DIFFUSE.md) the preparation
could depend on the proposed motion. Now fix one law per population
before drawing the signs. Allow arbitrary higher-order correlations.
Each pair of phases must be independent uniform. As before the initial
readout phase X is uniform independent of all controls.

Let d_j = r s_j w_j with w_j ≥ 0, Σ w_j² = 1, α = max w_j.
The s_j are independent fair signs chosen independently of the law.
Assume r → 0 and α → 0, with independent Gaussian phase errors of
standard deviation r per reading. The observer compares two readings
of the same preparation with equal prior odds of replay and motion.

**For a fraction tending to one of sign patterns, optimal success with
both full noisy phase readings tends to 53.8447%.** More precisely,
success converges in probability over signs. A specified binary sensor
achieves 52.3629% in the same sense. The decision rules below need no
knowledge of the sign pattern. Even an observer told the signs and
joint law has the same limiting full-reading optimum.

## The calculation

Write V_j = A′(z_j), where A(z) = arctan(√3 sin z). Each V has mean zero,
|V| ≤ √3 and E V² = 3/4 by the [circle integral](PHASE_ECHO.md).
Since |A″| ≤ 7/2, uniformly over signs and initial phases,

    |D/r − Y_s| ≤ 7r/4,       Y_s = Σ s_j w_j V_j.

For fixed real t let φ_s = E_z exp(i t Y_s). Average over signs
conditional on z. This gives a product of cosines. To evaluate the
second moment use an independent copy V′ of the entire vector.

    E_s φ_s     = E_z Π_j cos(t w_j V_j)
    E_s |φ_s|²  = E_{z,z′} Π_j cos(t w_j (V_j−V′_j)).

Here is a common estimate for both lines. Let U denote V or V−V′,
bounded by L = √3 or 2√3 respectively. The coordinates are pairwise
independent in either case. For |t| L α ≤ 1 the product differs from
exp(−t² S/2), S = Σ w_j² U_j², by at most t⁴ L⁴ α². This follows from
|cos x − exp(−x²/2)| ≤ x⁴ for |x| ≤ 1, telescoping contractive factors
and Σ w_j⁴ ≤ α². Also Var(S) ≤ L⁴ α² by pair independence. Taylor
expansion on S ≥ 0 bounds the error in replacing the mean exponential
by exp(−t² E S/2) by t⁴ L⁴ α²/8. The respective means E S are 3/4
and 3/2. Thus for 2√3 |t| α ≤ 1,

    E_s |φ_s − exp(−3t²/8)|² ≤ 183 t⁴ α².

Indeed the second-moment error plus twice the first-moment error costs
at most (9/8)(144+18) t⁴ α². This controls typical signs for each fixed
preparation. It does not claim that a single sign pattern defeats every
preparation.

## Why the limit controls optimal decisions

The first noisy phase is uniform independent of the wrapped difference.
Before wrapping, divide the difference by r. On replay it has law N(0,2).
Under motion its characteristic function differs from exp(−t²)φ_s by
at most exp(−t²)|t|7r/4. The expected absolute error from exp(−11t²/8)
therefore vanishes pointwise and is dominated by 2 exp(−t²).
Integrating the Gaussian Fourier representation gives convergence in
expected sup norm of the densities to the N(0,11/4) density. On any
bounded interval this implies expected L¹ convergence. The tails are
uniformly small by the bounded second moment of Y_s (3/4 for every s),
the deterministic remainder and Gaussian noise. Wrapping into
[−π/r,π/r) changes total variation by at most the tail probability
outside this interval. Thus the full-reading experiments converge
in expected total variation, hence in probability.

For the two limiting normal laws choose motion when the absolute
normalised difference exceeds

    c = √(log(11/8)/(1/2−4/11)) ≈ 1.52818.

The densities cross at ±c, so this achieves optimal success
1/2 + [erf(c/2)−erf(c/√5.5)]/2 ≈ 0.53844706.
For sign(sin(BX)) choose B = floor(0.9/r) and call a flip motion.
The [binary correlation series](ECHO_NOISE.md) gives limiting success

    1/2 + (2/π²) Σ_{k positive odd}
          [exp(−(0.9k)²) − exp(−11(0.9k)²/8)]/k² ≈ 0.52362881.

The series is dominated by a summable multiple of 1/k². This particular
sensor is a lower bound on binary performance.

## What changing the observation interval can do

For the three-wise preparation hiding equal positive residuals, keep
the same law and magnitudes. Almost every sign pattern in the counting
sense above restores a positive advantage. The [log-prime recurrence
argument](ECHO_DIFFUSE.md#realisation-with-distinct-log-prime-rates)
allows every signed target to be approached from the same initial
ensemble at arbitrarily late elapsed times. Choose coordinate tolerances
r²/m, so the resulting error in D/r is at most √3 r by the Lipschitz
bound. With the same noise scale this leaves the limits unchanged.
This compares alternative observation intervals from the prepared start.
It gives no distribution of waiting times and does not require reversing
any oscillator. The signs describe residuals modulo whole turns.

[Lean](PhaseEcho.lean) checks the cosine-to-Gaussian estimate and its
finite product version. The two-copy argument and statistical limits
are analytical. [Tests](test_echo_signs.py) check the two-copy identity
on a finite torus grid, enumerate sign patterns for a discrete surrogate,
and integrate both Gaussian decisions independently of the formulas.

[Elapsed-time sampling](ECHO_ENTRIES.md) treats the frequencies of
visits, inward crossings and closest approaches for log-prime rates.
