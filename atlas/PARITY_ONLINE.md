# Learning and reusing the same records

In the [decision-retaining model](PARITY_ENVELOPE.md), one deterministic
controller works for every unknown fixed noise e in [0,1/2] and every
stopping horizon N fixed independently of the inputs. Starting blank,
with a final reset, its total local Shannon loss is

    N [h(1/4) + min_r L(e,r)] + O(√N log(N+1))

uniformly in e. It uses O(√N) bits of state between symbols. This counts
the state of a mathematical transition system, excluding the workspace,
runtime and energy of evaluating its transition functions. All decisions
are exact even on zero-probability words. The result assumes independent
blocks, a free schedule and free output reads. It makes no assertion about
data-dependent stopping or changing noise.

## An observable noise sample

Use batches of lengths 1,2,3,... . At the start of batch m there have been
n = m(m−1)/2 blocks. Freeze the past total U of D Z products. Estimate e
by clipping 4U/n to [0,1/2], using zero for the first batch. On D = 1
we know Q = 0, so D Z is Bernoulli(e/4). Independence and variance give
E|estimate − e| ≤ 2/√n for n positive.

Use the [batch controller](PARITY_BATCH.md) with k = floor(m/3) queue
bits and an additional count K of D Z products within this batch. Update
K only at Z. The previous decisions J in this batch remain visible, as
does U. Conditional on J, the old K uses noise from accepting blocks alone
and is independent of the request count, the queue and the current block.
Hence it changes neither mutual information at the middle state. At the
last symbol the additional information charged is exactly

    I(Knew;Z | J,D) = H(Knew | J,D) − H(Kold | J).

The equality follows by subtracting D Z given D,Z. The same conditional
independence removes the other state components from this expression.
The sum telescopes to at most log₂(m+1), even for an incomplete batch.
This adds a second logarithmic charge to the request count in the batch
proof. At conversion, merge K into U and clear the other old registers
after deriving the next queue. Deterministic input-free updates contribute
zero adjusted charge, with actual reset losses included by telescoping.

## Preventing bias in the queue

The estimate and the source decisions share data. To avoid assuming
independence, group the previous m−1 decisions by their number W of ones.
Given W and U, the lexicographic rank is uniform on M = binom(m−1,W)
positions. Indeed each arrangement has equal probability, and the
contribution to U conditional on that arrangement is binomial(W,e),
independent of order. Earlier batches are independent of the arrangement.

Use rank/M as the left endpoint for the target product distribution.
Conditional on W,U the coupling error is at most 2^k/M. Averaging gives

    2^k E[1/M] ≤ 2^k m (3/4)^(m−1).

Each weight class contributes at most (3/4)^(m−1) after cancelling M.
This error and the request overflow bound exp(−m/72) decay exponentially.
The binary conditional entropy argument in the batch note therefore costs
O(1) per batch, including short batches via the trivial bound. U is frozen
and independent of the fresh inputs, so all adjusted information terms
can be averaged conditional on U. The comparison uses the same U in both
systems. No independent training or randomness source is supplied.

## Choosing the rate and summing the errors

Round the minimiser at the estimate upward to the 1/m grid. At zero
estimated noise use r = 1. Otherwise use the first nonnegative derivative
on the interior grid, defaulting to 1. The [implementation](parity_online.py)
compares integer powers, using convexity of L.

For fixed r, changing e by d ≤ 1/2 changes L by at most 3h(d)/2.
In the envelope formula each affected entropy argument changes by at
most d and their absolute coefficients sum to 3/2. For fixed e, changing
r by t ≤ 1/2 changes L by at most h(t/4) + h(t)/4. Indeed
L = H(A | D,Z) − h(r)/4 for the edge bit A (fixed on acceptance).
Couple the two edge bits using a common uniform draw on 01. They disagree
with probability t/4, so each can be recovered from the other and the
disagreement bit. This controls the conditional entropy difference.

Compare the chosen rate and the true minimiser at both noise parameters.
By Jensen the expected excess per block for m ≥ 2 is at most

    3h(min(1/2,2/√n)) + h(1/(4m)) + h(1/m)/4.

This is O(log(m+1)/m). Including both counts and coupling gives O(log(m+1))
per batch or any prefix of that batch. At most O(√N) batches start by N.
The envelope supplies the lower bound, giving the stated rate. Only the
current decision list, queue, counters, prefix parity and edge need persist.

## Evidence

[Tests](test_parity_online.py) check conditional ranks, queue error, rate
rounding, schedule and the learning charge against a raw reset ledger on
all 512 three-block words. [Lean](ReversibleRead.lean) checks two-potential
telescoping and loss transfer given their inequalities. The probability
and asymptotic arguments remain analytic.
