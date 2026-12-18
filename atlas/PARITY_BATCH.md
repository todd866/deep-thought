# Past decisions attain the memory bound asymptotically

Under the [decision-retaining model](PARITY_ENVELOPE.md), for each fixed
known noise e in [0,1/2], the minimum average local loss as the horizon
grows converges to

    h(1/4) + min_{0 ≤ r ≤ 1} L(e,r).

The controller is deterministic and starts blank. No external random bits
are supplied. The construction uses growing memory and charges for its final
reset. There is no claim of finite-horizon equality at general noise, a
physical heat cost or a bound on the work of evaluating a transition.

## Controller

Use batches of m blocks. During the first batch compute the decisions and
save them. At each batch boundary replace the previous m decisions by a
queue of k = floor(m/3) bits approximating independent Bernoulli(r) draws.
Discard any previous queue and counter. This deterministic conversion
without input costs zero **after** adding the change in state entropy.
Actual erasure losses are included because these adjustments telescope
from the blank state through the final reset.

In each new batch retain the list J of decisions so far, the number C of
requests and the unused queue. Track prefix parity P. At Y write the
decision D and the edge B of the posterior construction. Use the diagonal
on 00, vertical on 10 and a fixed accepting label on 11. Only 01 requests
a bit, selecting the vertical edge on one. Increment the count even after
exhaustion and use zero on overflow. At Z discard the edge, keeping D as
the newest entry in J. Every answer is exact even on impossible histories.

## Ideal comparison and the cost of the count

First compare the three mutual informations from the envelope proof to
those obtained with ideal independent queue bits and fresh draws after
overflow. This is a comparison of distributions only. No free draws are
assumed in the implemented controller. In the ideal comparison the unused
suffix is independent of all fresh variables given its length, which is
known from C. Write B for the edge including D, X for the indicator of 01
and C for the count **after** this step. J excludes this step's decision.

The adjusted prefix charge is one. The remaining expression is

    I(B,C,J;Y) − I(B,C,J;Z) + I(D,C,J;Z).

Dropping C,J gives the desired expression for r. J is independent of the
fresh block and the ideal edge. By the chain rule the difference is

    I(C;Y | B,J) − I(C;Z | B,J) + I(C;Z | D,J)
      = I(C;B,Y | D,J) − I(C;B | D,J,Z)
      ≤ I(C;X | D,J).

Indeed C is the old count plus X. Given J,D,X, the old count is independent
of the fresh variables and the selected ideal bit. The right side equals

    H(C | J,D) − H(old count | J).

These terms telescope within the batch to at most log₂(m+1). Keeping the
count visible matters. Treating each request as an invisible event would
omit this part of the accounting.

## Making the queue from decisions

Previous decisions are independent Bernoulli(1/4) symbols, independent of
the new batch. Partition the unit interval into their lexicographic word
probabilities and map each left endpoint into the corresponding target
interval for a k-bit Bernoulli(r) word. Coupling both partitions with a
uniform point gives disagreement probability at most 2^k (3/4)^m. Only
source intervals crossing a target boundary can disagree. The largest
source interval has length (3/4)^m. The [implementation](parity_batch.py)
uses exact rational comparisons without enumerating the target words.

Requests are independent Bernoulli(1/4). Exceeding k means exceeding m/3.
By the exponential moment at log(3/2), the overflow probability is at most
(9/8)^m (2/3)^(m/3) ≤ exp(−m/72). Thus actual and ideal states at each
step agree under a coupling except with probability at most

    δ = 2^k (3/4)^m + exp(−m/72).

For δ < 1/2, each of the three mutual informations differs by at most
h(δ)+δ. The fresh variable is binary and shared. Condition its entropy on
the disagreement flag. This changes either conditional entropy by an
amount in [0,h(δ)], with identical agreement terms and at most δ difference
on disagreement. Otherwise use the trivial one-bit bound.

Consequently the excess per deployed block over h(1/4)+L(e,r) is at most

    log₂(m+1)/m + 3 min(1,h(δ)+δ)    for δ < 1/2,

with the second term replaced by 3 otherwise. Both errors vanish. Take
m = floor(√N) and use a simple blank-start strategy on leftover blocks.
Startup and leftovers cost O(m) since each block's adjusted charge is
bounded by three. Rational r can approach any minimiser by continuity.
Together with the envelope lower bound this proves the stated limit.

## Size of the effect

At e = 1/5, r = 13/20 and m = 5000 the deployed upper bound is about
1.211272 bits per block, below the 1.213610 of one-decision feedback.
Including one startup batch of immediate decisions held until conversion
costs at most (1.311279 + 49 × 1.211272)/50 < 1.213273 bits per block
over 250,000 blocks. During startup the prior list is independent of the
fresh block and adds zero adjusted cost. This is an upper bound, not a
simulation of 250,000 blocks. At the earlier matching noise a single
retained decision already attains the bound without batching.

[Tests](test_parity_batch.py) compare the adjusted expression to the raw
ledger with reset on a complete three-block deployment, including overflow.
[Lean](ReversibleRead.lean) checks the algebraic cancellation given the
information identities and the batch telescoping inequality. The probabilistic
proof and asymptotic conclusion remain analytic.

[Online extension](PARITY_ONLINE.md) removes the known-noise and known-horizon requirements.
