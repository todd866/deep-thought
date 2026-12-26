# A three-tick lock with infinite expected time left

Choose a stationary observation time. Write 1 for clocks in agreement
and 0 for disagreement. Two observers can report radically different
durations for exactly the same system.

* An observer who sees a transition 0→1 waits **three ticks on average**
  from the first 1 to the next 0.
* An observer who looks at a random tick and sees 1 has **infinite mean
  waiting time** to the next 0. The wait is finite almost surely.

This is an instance of the renewal inspection paradox. Its relevance
here is that an arbitrarily long finite record can have exactly the same
law in a model with a hard upper limit on every lock.

## Dimension-free constraint

Let F preserve a probability measure μ and G be the measurable agreement
set. No finite dimension, independence, mixing or invertibility is needed.
Let Rₙ mean agreement now and through the next n ticks. Let Eₙ mean
disagreement now followed by at least n+1 ticks of agreement. Then

    μ(Eₙ) + μ(Rₙ₊₁) = μ(Rₙ)
    Σ_{n=0}^{N−1} μ(Eₙ) + μ(R_N) = μ(G).

Indeed partition the preimage of Rₙ according to current agreement.
Hence entry into permanent agreement has probability zero. By stationarity,
a countable union over possible entry ticks is also null. Trajectories
already permanently locked can have positive mass. When μ(E₀)>0, the
mean duration at entry is (μ(G)−lim μ(R_N))/μ(E₀), by the tail sum.
This bounds newly acquired locks even on an infinite-dimensional space.
It need not hold for a specially prepared nonstationary ensemble.

## An explicit reversible history model

Concatenate independent cycles consisting of one 0 and L ones, where

    Pr(L ≥ j) = 2/((j+1)(j+2)),   j ≥ 0.

The mean of L is 1 by telescoping. For a stationary origin choose the
containing cycle with length bias (L+1)/2, then a uniform position in it,
with ordinary independent cycles on both sides. Each position in a cycle
of length l+1 has mass Pr(L=l)/2. Advancing preserves this law by balance
at joins. The shift on two-sided histories is invertible.

The agreement fraction is 1/2 and the entry rate is Pr(L≥1)/2 = 1/6.
At entry L is conditioned on positivity, so its mean is 3. A cycle offers
max(L−n,0) starting positions for Rₙ. Thus μ(Rₙ) = 1/(n+2). Conditional on
agreement now the waiting time W to the next 0 satisfies

    Pr(W > n | agreement now) = 2/(n+2).

The harmonic sum diverges while these probabilities tend to zero. To
realise actual clock readings, advance an independent uniform reference
phase modulo q ≥ 2 and show the second clock one phase ahead at zeros
and equal at ones. This encodes the agreement trace. It does not derive
a coupling law from oscillator physics.

## A finite observation cannot certify the divergence

For any M ≥ 1 keep probabilities below M and replace every L ≥ M by
2M+1. This is the exact conditional mean on that tail, since

    E[(L−M)₊] = 2/(M+2) = (M+1) Pr(L≥M).

The mean, agreement fraction and entry rate are unchanged. Every lock
now ends within 2M+1 ticks. Nevertheless **all stationary binary clip
probabilities through length M+1 agree exactly**. To see this, split on
the first visible 0. The probability of no 0 in a clip of length n is
E[(L−n+1)₊]/2, unchanged for n ≤ M+1. Differences give the first-zero
law. Following that zero the remaining at most M symbols are generated
by fresh cycles, whose first M symbols agree under the replacement
coupling. At length M+2 the all-ones probability changes because mass
at L=M is positive and the positive-part function now bends inside the
replaced tail.

The capped model has a finite countdown description with fresh draws.
Its reversible realisation uses two-sided histories. A finite countdown
with randomness is distinct from a finite autonomous permutation.

[Lean](LockTail.lean) proves measurability, the two measure identities,
zero probability of permanent entry and the example's scalar identity.
[Audit](check-lock-tail.sh). [Tests](test_lock_tail.py) check exact moments
through M = 80, all clip laws for neighbouring caps through M = 6 and
the stationary balance. Renewal and finite-law deductions are on paper.
See [finite capture](LOCK_DURATION.md) and [recurrence](BLANK_RECURRENCE.md).

[Sharp extension bounds](LOCK_ENVELOPE.md) classify all possible longer lock probabilities compatible with an arbitrary finite stationary clip law.
