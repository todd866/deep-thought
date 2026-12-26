# A clock invisible to every small collection of readings

Pick a block length M ≥ 2. Concatenate independent binary words of length
M, randomising the origin uniformly modulo M for stationarity. Each word
has probability 2⁻ᴹ(1 + ρ times its parity sign), where the sign is +1
for even parity and −1 otherwise, and 0 < |ρ| ≤ 1. The record contains
no boundary marks.

**Any M−1 distinct readings, however widely separated, are independent
fair bits. Yet exactly 2M−1 states are necessary and sufficient to generate
the law with an autonomous time-homogeneous edge-emitting machine.**

For M = 5 the largest rank of a centred past/future covariance matrix
when each individual feature reads at most h bits on its own side is

| h | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Rank | 0 | 0 | 2 | 4 | 8 |

The first four columns allow arbitrarily many features and arbitrarily
long histories. In particular, all pairwise statistics agree with a fair
coin. The last column certifies nine states.

## Two kinds of memory

At a boundary one state suffices. At each of M−1 interior positions
store the running parity in one bit. Generate M−1 fresh fair bits, then
choose a final bit giving the required even probability (1+ρ)/2. Start
the machine uniformly over positions, with fair parity in the interior.
This realises the stationary law. At ρ = 0 one state suffices instead.

Conditioned on the alignment, the expected product of signs (−1)^bit
over a finite set vanishes unless the set consists of complete blocks.
Each complete block contributes a factor ρ. This follows by flipping one
selected and one omitted bit in a partial block. It proves the small-set
independence claim by expanding binary indicators in signs.

Cut just before position 0. For h < M expand each feature in sign products
on subsets of its inputs. Two nonempty products on opposite sides can
correlate only if together they form exactly the block crossing the cut.
They must use the last i past bits and the first M−i future bits, with
M−h ≤ i ≤ h. Each such pair contributes ρ/M and different pairs have
zero cross terms. The attainable rank is therefore max(0,2h−M+1).
This also covers adaptive probes of depth h by expanding their leaf
indicators. The rank concerns individual features before any nonlinear
combination that reads more bits.

Now take all M−1 split pairs. Add M−1 pairs of length-M products, one
on each side. Pair i uses positions [−i−M,−i) and [M−i,2M−i).
Its two windows align exactly when the cut is i places into a block.
Each mean is ρ/M. The cross moment is ρ²/M for equal indices and zero
otherwise. The gap between windows prevents a partial block on one side
from being completed on the other. Mixed short and long products have
zero cross moment because the total length is not a multiple of M.

The centred sign covariance thus has two diagonal blocks

    (ρ/M) I,       (ρ²/M²)(M I − J),

with J the all-ones matrix of size M−1. Both are invertible since
(M I − J)(I + J) = M I. In any r-state generator the state at the cut
makes past and future conditionally independent. Centred covariances
factor through the r−1 differences between future means at each state
and a reference state. Rank 2M−2 therefore forces r ≥ 2M−1. The same
argument bounds all larger feature families by 2M−2 using the construction.

## Information retained across the cut

Each infinite half recovers the phase almost surely. Average the signs
of successive M-bit windows at each offset. The aligned mean is ρ and
every other mean is zero. Splitting each sequence into even and odd
windows gives independent samples within each subsequence, conditional
on phase, so the strong law applies. This works for arbitrarily small
nonzero bias if the available history grows without limit.

Both halves share log₂ M bits of phase. Given phase, only a split block
can carry further information. Its two partial parities are fair with
disagreement probability (1−ρ)/2, and conditional on those parities the
two subwords are independent. Thus the mutual information in bits is

    I(past, future) = log₂ M + (1−1/M) [1−H₂((1−ρ)/2)],

where H₂ is binary entropy. At |ρ| = 1 this equals the constructed state's
Shannon entropy. Conditional independence gives I(past, future) ≤ H(state)
for any generator, so the construction also minimises state entropy there.
At zero bias there is no recoverable phase. The discontinuity concerns
infinite histories. Every fixed finite record law varies continuously.

## Single-record check

[Record Rank](RECORD_RANK.md) applies to the binary parity indicators,
whose covariances are one quarter of the sign covariances. The population
margin is 1 / (4 M (M−1) (1/|ρ| + M/ρ²)). Use disjoint trials of length
5M+1 with the cut after 2M bits. The stride visits all phases, and the
unused gap ensures trials use disjoint source blocks given the origin.
Equal sampling of offsets recovers the stationary moments by averaging.

Run python3 -B -m atlas.parity_clock. For M = 5, even parity, seed 731,
three million trials (78 million bits), the measured margin was 0.00207661
against 1/480 predicted. The conservative p-value for at most eight
states was 6.32 × 10⁻¹⁰. The design specifies M in advance. This synthetic
example assumes the block structure and update order. It demonstrates
an observable consequence of hidden organisation without deriving its origin.

[Lean](ParityClock.lean) verifies the inversion, trivial kernel, conditional
state bound and index inequality. [Audit](check-parity-clock.sh).
The moment calculation, stochastic factorisation and entropy identity
are paper arguments. [Tests](test_parity_clock.py) check the exact
covariances, small supports, rank pattern, packed implementation and
simulation. [Code](parity_clock.py).

[Hiding a process in the clock](PARITY_SOURCE.md) extends the construction to correlated source symbols.
