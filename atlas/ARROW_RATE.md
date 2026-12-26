# When finding the clock limits finding the arrow

Use the [hidden six-cycle](PARITY_ARROW.md), M ≥ 2, equal prior odds
of forward and reversed playback, independent bit flips of probability p.
Write r = |1−2p|^M, s = √(1−r²), A = s^(1/3), B = (1+s)/2 and
R = max(A,B). If e(N) is the least possible classification error on N
consecutive readings, then

    lim −log e(N) / N = −log R / M.

Logs are natural. For five-bit blocks the two mechanisms exchange
dominance at about 0.286% flips per bit (taking 0 ≤ p ≤ 1/2).

| Flip probability | Harder alternative | Rate per reading |
|---:|---|---:|
| 0 | Displaced boundaries | 0.138629 |
| 0.001 | Displaced boundaries | 0.112286 |
| 0.01 | Reversed pattern with aligned boundaries | 0.056622 |
| 0.10 | Reversed pattern with aligned boundaries | 0.003786 |

With perfect sensors a wrong boundary can mimic reversal for arbitrarily
long finite clips. Supplying the true boundaries removes that ambiguity
and makes a complete six-block cycle decisive. This is a limit on inference
from the record. It does not measure dissipated heat.

## A finite sandwich

Set K = 6M and take N = bM with b a positive multiple of six. Then

    R^b / (2K(b+1)) ≤ e(N) ≤ K R^(b−3) / 2.

Each direction mixes K equally weighted choices of offset and cycle phase.
Error is half the sum of pointwise minima of the two distributions.
It is at least the overlap of any single cross-direction pair divided by
2K. It is at most the sum of all pair affinities divided by 2K, where
affinity is the sum of square roots of products of corresponding masses.
The upper inequality follows by expanding the two sums of square roots.

Relative to fair independent raw bits, a component's density is the
product of factors 1+rZ over complete blocks. Z is the parity sign
multiplied by the expected orientation sign, absorbing any common sign
of the noise contrast. Partial blocks are fair.

### Same boundary

The mismatch counts against the six reflected shifts of 001011 are
2, 2, 4, 2, 2, 6. Each mismatch contributes affinity s, each match one.
There are at least b/3−1 mismatches after allowing one incomplete block,
so the affinity is at most A^(b−3). For a fully aligned best shift there
are exactly d = b/3 mismatches, an even number. On the tie with d/2
positive signs the two densities agree. Its mass is

    choose(d,d/2) (s/2)^d ≥ A^b/(d+1),

since the central binomial coefficient is largest.

### Different boundaries

Under fair bits the two grids of complete parity signs are jointly
independent and fair. Every nonempty selection of windows has a unique
leftmost start, whose bit occurs once in the product. Hence every
nonconstant sign moment vanishes. Each grid has b or b−1 complete
windows. Each factor contributes mean square root
(√(1+r)+√(1−r))/2 = √B. Affinity is at most B^(b−1).

For a lower bound choose grid starts 0 and 1. Extend the clip by one bit
so both have exactly b complete windows. Marginalising back cannot reduce
overlap. Under the probability law proportional to the geometric mean
of the two densities, the two positive-sign counts are independent with
the same distribution, since their factors separate and have identical
weights. Their tie probability is at least 1/(b+1) by Cauchy–Schwarz.
On ties the two densities agree, contributing at least B^b/(b+1) to
overlap. This includes r = 1, when only the all-positive tie survives.

Taking the better lower bound and summing the K² upper bounds proves
the sandwich. Error decreases weakly with clip length, so adjacent
multiples of 6M squeeze the rate for every length.

## Crossover

For A < 1 the difference 2(B−A) factors as (1−A)(1−A−A²).
The interior equality is A = (√5−1)/2, giving

    p* = [1 − (1 − ((√5−1)/2)^6)^(1/(2M))]/2.

The golden ratio enters through this cubic for the six-cycle's particular
mismatch fraction. At p = 1/2 both directions are identical and the rate
vanishes. The crossover concerns the long-record exponent, with no claim
of a discontinuity in any finite observation law.

[Lean](ArrowRate.lean) checks the mixture inequality, tie bound, crossover
sign and mismatch counts. The probabilistic reduction and asymptotic
argument are on paper. [Audit](check-arrow-rate.sh). [Tests](test_arrow_rate.py)
compare [exact pair overlaps](arrow_rate.py) to direct raw-bit enumeration,
check the lower bound on a full mixture, and test both rate branches.

[Autonomous decisions](ARROW_COMMIT.md) bounds the memory an observer needs when it must choose its own stopping point.
