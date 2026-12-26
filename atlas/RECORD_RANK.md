# Testing memory from a single binary record

[Reset Run](RESET_RUN.md) constructed a different test for each possible
smaller generator. Here one statistic works against all of them. Choose
M ≥ 2 and the record length in advance. The null is any autonomous
time-homogeneous edge-emitting generator with at most k = M−1 states,
arbitrary starting law and fresh randomness. No mixing rate is assumed
under the null. The only inputs are M and the observed bits.

## Test

Use n disjoint complete blocks of 2M bits. Within each block label the
positions 1−M through M. Take Aᵢ = X₋ᵢ and Yⱼ = X[M−j] for indices
0 through M−2. Compute the empirical
cross covariance Hᵢⱼ = mean(Aᵢ Yⱼ) − mean(Aᵢ) mean(Yⱼ).

If H is singular set G = 0. Otherwise set G = 1 / Σᵢⱼ |(H⁻¹)ᵢⱼ|.
For every positive threshold t,

    Pr_null(G ≥ t) ≤ 4k exp(−2 n t²).

The [implementation](record_rank.py) reports G and a conservative p-value
by replacing exp(−x) with (1+x/256)^(−256) and clipping at one.
Both use exact rational arithmetic. Searching multiple lengths, features
or values of M requires a multiple testing correction or fresh data.

## Why adaptive hidden histories do not spoil the test

Fix any null generator. For each state s just before Y's half of a block,
let xⱼ(s) be the mean of Yⱼ starting there. With r ≤ k states there are
at most r−1 linear constraints to make Σ vⱼ xⱼ(s) constant across states.
Choose such a vector with Σ |vⱼ| = 1 and call the constant C. This vector
is fixed by the null before the data are drawn. The statistic never uses it.

Write F = Σ vⱼ Yⱼ. Given the entire past up to the cut, including the
hidden state, F−C has mean zero. It lies in a fixed interval of width
one containing zero, since each Y is binary and the weights have unit
absolute sum. For each i the two quantities Aᵢ(F−C) and (1−Aᵢ)(F−C)
are in the same interval and have conditional mean zero given all
earlier blocks. Their respective empirical averages Uᵢ and Wᵢ satisfy

    (Hv)ᵢ = (1−mean(Aᵢ)) Uᵢ − mean(Aᵢ) Wᵢ.

If both averages have magnitude below t so does this coordinate.
If every coordinate is below t and H is invertible, then
1 = ‖v‖₁ ≤ Σ |(H⁻¹)ᵢⱼ| maxᵢ |(Hv)ᵢ| forces G < t.

For completeness, the conditional log moment generating function of
each increment has value and derivative zero at zero. Its second
derivative is the variance under exponential tilting, at most 1/4 by
the same unit interval bound (measure squared distance to its midpoint).
Integration bounds it by λ²/8. Iterating conditional expectations and
using Markov's inequality at λ = ±4t gives the two-sided bound
2 exp(−2nt²) per average. Union over 2k averages proves the claim.
The proof works equally for any fixed k binary past features and k
bounded [0,1] future features on disjoint halves of fixed-size blocks.

## Power against a resetting clock

For the uniform resetting model with advance probability 0 < q < 1
and independent flip probability p ≠ 1/2, write c = 1−2p and
D = diag(q^i). The stationary population matrix is

    H = (c² q^M / M²) D (M I − J) D⁻¹,

where J is the k by k all-ones matrix. Since k = M−1 the middle
inverse is (I+J)/M. Thus the population statistic is positive,

    G = c² q^M / (M (k + (Σ q^i)(Σ q^(−i)))).

For any initial phase, empirical entries converge in probability.
A redraw between two blocks erases the earlier block's influence,
so covariances of bounded block functions separated by h blocks
are bounded in magnitude by q^(2M(h−1)) for h ≥ 1. Summing gives
variance O(1/n), while initial bias averages to O(1/n) by the same
coupling. Continuity of inversion now gives consistency at fixed
significance. A deterministic periodic source can alias with the
sampling blocks when q = 1. The test can then miss a real clock.

## Reproduction

Run python3 -B -m atlas.record_rank from the repository root.
Two simulations use seed 731, q = 0.95, p = 0.05, 2,500,000 readings
each and the same test M = 5.

| Simulated phases | G | Conservative p-value for at most four states |
|---:|---:|---:|
| 4 | 0.00002728 | 1 |
| 5 | 0.00632080 | 7.09 × 10⁻⁸ |

These are simulations. A large p-value is inconclusive. Rejection
constrains the generator class, with no claim that a unique physical
mechanism has been recovered. Arbitrary external control, continuous
memory and clock-dependent transition rules fall outside that class.

[Lean](RecordRank.lean) checks existence of the constant contrast,
the centering inequality, inverse bound and rejection implication.
The martingale and consistency arguments are on paper.
[Audit](check-record-rank.sh) and [tests](test_record_rank.py) cover
the algebra, exact population examples, block indexing, aliasing
and the two simulations.

[Parity Clock](PARITY_CLOCK.md) uses higher-order features to expose memory invisible to pairwise measurements.
