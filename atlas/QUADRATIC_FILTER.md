# A phase visible only to all six sites

Start with the conditional six-site state in [Pair witness](PAIR_WITNESS.md).
Add an explicit averaging operation after preparation. This separates two
questions. Does a phase survive only in the full six-site readout? Does
that require genuine six-party entanglement?

| Spacing x | Genuine multipartite concurrence after averaging | Probability of reading the correct phase |
|---|---:|---:|
| 0.000200 | 0 | 66.65% |
| 0.000100 | 0.17322 | 75.26% |
| 0.000050 | 0.15492 | 73.84% |
| 0.000025 | 0 | 67.57% |

Every proper subset gives exactly 50% for the two equally likely phases.
The values are conditional on successful flagging. The zeroes apply to the
averaged state. They imply biseparability, which allows mixtures of different
bipartitions and entanglement within groups. The original unaveraged state
at these two spacings remains unclassified by this calculation.

## A correlated set of local rotations

Keep original zero-based site indices j = 0,1,2,4,5,6. Let Z have eigenvalues
the signs of the word. For one uniformly chosen integer k from 0 through 62,
apply the product of local rotations exp(i π k w(j) Z_j / 63) and discard k,
where

    w(j) = 1 + 30j + 28j².

The same k is used on all sites. This is a designed operation. Averaging
with independent k at each site could destroy the desired coherence.
For word i define charge by summing w(j) times half the difference of
the target sign and the word sign at j, modulo 63. Matrix elements acquire
a root of unity raised to k times a charge difference. The geometric sum
keeps exactly the equal-charge entries.

In the order 0,4,1,6,2,5, the signed weights relative to word 99 are
1,2,4,8,16,32 modulo 63. The charge is the binary number of deviations
from 99 modulo 63. Thus only 99 and its six-site complement 141 share
a charge. All diagonal entries survive and exactly one off-diagonal pair
can survive. The 63 distinct labels are minimal for a filter based on
equality of labels that separates all other pairs. This makes no claim
about the minimum laboratory cost of implementation.

## Phase and readout

A further product evolution exp(i Σ p(j) Z_j / 2) changes the relative
phase of the surviving pair by

    p(0) − p(1) − p(2) + p(4) + p(5) − p(6).

For p(j) = a + bj + cj² + dj³ this equals −36d. Uniform, linear and
quadratic phase profiles are invisible. A known d = Ωt would produce a
periodic signal of angular frequency 36|Ω|, with a phase reference needed
to calibrate it. A stationary preparation by itself supplies no ticking.

Compare d = 0 and d = π/36. The two states have opposite real coherences
of magnitude C and identical populations. Tracing out any one site removes
both coherence terms because the two words differ there. This proves
equality of all proper reduced states, including for arbitrary joint
measurements on a retained subset. It assumes no access to the discarded
random rotation label or other side information.

Measure X locally at every site and multiply the six signs. The product
operator swaps complementary words, so its mean is ±2C. Choosing the
corresponding sign gives success 1/2+C. This is optimal for equal priors.
The difference of states has only a two-dimensional nonzero block with
eigenvalues ±2C. A binary effect between zero and identity can therefore
change outcome probability by at most 2C. Individual measurements can be
local, but their results must be combined.

## Exact entanglement test after averaging

The filtered density matrix is an X matrix. Equation (5) of
[Hashemi Rafsanjani et al.](https://arxiv.org/abs/1208.2706) gives its
genuine multipartite concurrence. All non-target terms are nonpositive
because their coherences vanish. The result is exactly twice the positive
part of the pair margin G from the earlier calculation. That margin is
unchanged by the filter. Continuity therefore implies at least two changes
of entanglement status in the filtered family, without proving uniqueness
of the boundaries. The full readout remains informative on both sides.

## Verification boundary

[Lean](QuadraticFilter.lean) checks the integer encoding, collision and
omitted-site conditions, label bound, geometric sum assuming distinct
roots, cubic response and scalar readout and maximum identities. The
quantum interpretation and reduction to X matrices are paper arguments
using the cited theorem. [Integer endpoints](check_pair_witness.py)
bound C and G by the stationary residual calculation. The tests independently
use the original signs and check the table intervals. Run
atlas/check-quadratic-filter.sh and python3 -B -m unittest
atlas.test_quadratic_filter atlas.test_pair_witness.
