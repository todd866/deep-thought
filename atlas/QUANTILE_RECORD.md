# How many bits does the speed distribution need?

Let B > 0 be a known launch speed cap. For worst-case W₂ error δ on
empirical absolute speed laws with arbitrary population size, the optimal
record length has order B/δ as δ/B tends to zero. This counts retained
bits, excluding shared parameters and temporary measurement storage.
The result applies to any bounded one-dimensional empirical distribution.

## Upper bound with an explicit decoder

Rescale to [0,1]. Choose M a power of two. Represent the law by its
nondecreasing quantile function on the unit probability interval.
For each dyadic cell of width h let r be the essential range width of
the quantile there, ignoring endpoints of measure zero. Split the cell
in half if hr > 1/M². No split is needed at depth 2 log₂ M.

At each depth j, monotonicity gives sum of range widths ≤ 1. Thus
there are at most min(2^j, M²/2^j) splits. Summing before depth log₂ M
gives at most M−1, and summing from there gives at most 2M. Hence there
are at most 3M leaves. Round each leaf's range midpoint to the nearest
multiple of 1/M, rounding ties up. These levels remain ordered.

Couple each probability point to its leaf value. With d = 1/M, each
leaf contributes squared cost at most

    h ((r+d)/2)² ≤ (h r² + h d²)/2 ≤ d² (r+h)/2.

All leaves together have total width one and total variation across their
individual ranges at most one. Hence W₂ error is at most B/M.

The prefix code traverses the tree in preorder. A one marks a split.
A zero marks a leaf, followed by its nonnegative level increment in unary
(ones terminated by zero), starting from level zero. For L leaves this
uses 2L−1 node flags, L terminators and at most M increment bits. The
total is ≤ 10M−1. The decoder assigns mass 2^(−depth) to each leaf.
For fixed length, pad after the last leaf to the shared budget. The
[implementation](quantile_record.py) uses unpadded binary strings with
exact rational comparisons and requires the whole string to parse.

## Lower bound even with complete access to the source

Take m equal-mass atoms, one per equal spatial bin. Place each at the
quarter or three-quarter point of its bin according to one independent
bit. Sorted matching minimises squared distance and gives

    W₂² = B² Hamming/(4m³).

If decoding error is always ≤ B/(8m), any two inputs with the same
record differ in at most m/4 bits by the triangle inequality. Pick one
representative in each nonempty fibre. The number of inputs in the fibre
is at most the Hamming ball volume, bounded by

    Σ_{j ≤ m/4} binom(m,j) ≤ 3^(m/4) (1+1/3)^m.

Indeed each term in the weighted binomial expansion has multiplier
3^(m/4−j) ≥ 1 over this range. Thus fixed-length records need at least
(1−log₂(4/3)−log₂(3)/4)m ≈ 0.1887m bits. The same counting gives
this lower bound on record entropy under uniform source bits for a
deterministic encoder, because each record has probability at most
2^(−0.1887m) using the rounded-down coefficient. This is a distributional
statement. It does not by itself specify a physical erasure process.

Choose m = floor(B/(8δ)) for the lower bound and the smallest dyadic
M ≥ B/δ for the upper bound. This proves the order claim. Arbitrary
variable-length binary strings with a worst-case length limit can gain
at most one bit in this counting argument.

## Oscillator consequence

Apply the code after [harmonic inversion](HARMONIC_INVERSE.md). For
fixed B and early snapshot time, take K = M harmonics and channel error
at most 1/M². With enough iterations to reduce the initial error to B/M,
the retained record adds at most B/M to W₂ error by the triangle inequality.
Thus O(M) stored bits suffice for O(1/M) accuracy even though independent
fixed-point storage of all M readings at that precision uses O(M log M)
bits. This does not reduce the precision needed to acquire the readings.

In the seven-member simulation the [pipeline test](test_quantile_record.py)
gave the following results. Small improvements after rounding are incidental.

| M | Stored bits | W₂ before | W₂ after |
|---:|---:|---:|---:|
| 32 | 169 | 0.2466 | 0.2419 |
| 64 | 300 | 0.1615 | 0.1608 |
| 128 | 481 | 0.0904 | 0.0888 |
| 256 | 732 | 0.0466 | 0.0455 |

[Lean](QuantileRecord.lean) verifies the leaf and aggregate cost inequalities,
the level bound, bit arithmetic and collision implication. Tree construction,
monotonicity, transport identification, counting and entropy are paper
arguments. The Python codec is tested separately.
