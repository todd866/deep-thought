# What every finite lock record leaves undecided

Suppose the exact probabilities of **all** length-N binary clips are known
for a stationary process, N ≥ 2. A one denotes agreement. Put

    a = Pr(N consecutive ones)
    b = Pr(a zero followed by N−1 ones).

Across all stationary extensions of the same clip law, the probability
rⱼ of N+j consecutive ones has the sharp range

    max(0, a−jb) ≤ rⱼ ≤ a.

One extension attains every lower endpoint simultaneously. Another attains
every upper endpoint. Both can be realised by finite reversible systems
with invariant initial weights. There is no assumption of ergodicity.

For a,b positive, the smallest possible hard cap on run length is
N−1+ceil(a/b). The alternative extreme puts mass a on an always-locked
component. This component starts locked. It never enters from disagreement.
If b = 0 all extensions have permanent mass a. If a = 0 the record already
rules out runs of length N.

## Three histories with the same three-bit statistics

Choose uniform phase on the indicated loop, mixing before choosing phase.

| History | Probability of five ones | Permanent mass |
| --- | ---: | ---: |
| Repeat 01111 | 0 | 0 |
| Repeat 0111111011 | 1/5 | 0 |
| Repeat 011 with probability 3/5, otherwise all ones | 2/5 | 2/5 |

All three assign probability 2/5 to 111 and 1/5 each to 011, 110 and 101.
No other three-bit pattern occurs. Even the first two, each a single
periodic orbit, have different maximum durations.

## Why the bounds hold

Stationarity gives rⱼ−rⱼ₊₁ = Pr(0 followed by N+j ones), by splitting
on the preceding bit. These differences are nonnegative, decreasing in j
and at most b. Summing gives the lower bound. The upper bound is nesting.

## Why the other clip probabilities cannot tighten them

Form the directed graph of (N−1)-bit contexts with N-bit words as edges
from prefix to suffix. Stationarity balances incoming and outgoing masses.
Remove the all-ones self-loop of mass a. The remaining balanced flow splits
into simple cycles by repeatedly subtracting the smallest edge weight
around a positive cycle. Each step eliminates at least one edge.

Write v for the all-ones vertex. Cycles visiting v do so once each.
Their flow coefficients sum to b since the unique remaining incoming edge
is 0 followed by N−1 ones. Each visit gives a run of exactly N−1 ones
bounded by zeros. A cycle of length l and coefficient c is realised by
uniform phase with mixture weight lc, so each traversed edge contributes c.

* Upper endpoint. Leave these cycles alone and put the removed mass a on
  the all-ones history.
* Lower endpoint for b > 0. At each visit insert D extra all-ones self-loops.
  Split each visiting coefficient c in proportions 1−θ and θ between D = m
  and m+1, where m = floor(a/b) and θ = a/b−m. Multiply each new coefficient
  by its new cycle length for its probability weight. All old edges retain
  their flow. The inserted flow is b(m+θ) = a, so weights sum to one.
  A visit contributes max(D−j,0) starts of N+j ones. Averaging gives
  max(0,a−jb). If the data came from a single nonconstant loop, distributing
  its excess ones evenly among eligible visits also works on that same
  loop length.

## The entire set of possible continuations

For b > 0 any nonnegative sequence starting at a with nonnegative,
nonincreasing differences δⱼ = rⱼ−rⱼ₊₁ bounded by b is achievable.
Put f = lim rⱼ on the permanent component. Use the same cycle construction
with a countable split and Pr(D ≥ j+1) = δⱼ/b. These tails decrease to zero
and sum to (a−f)/b. Hence the inserted flow plus f is a, and the probability
of N+j ones is f+b E[(D−j)₊] = rⱼ. This gives a stationary mixture of
periodic histories. It does not claim every such continuation has an
ergodic realisation. For example, a positive permanent mass below one
precludes ergodicity.

[Lean](LockEnvelope.lean) checks nesting, decreasing entry probabilities,
the measure bounds for all horizons and interpolation between adjacent
integers. [Audit](check-lock-envelope.sh). [Tests](test_lock_envelope.py)
check the two endpoints on every binary loop containing a zero through
length nine for N from two through seven. The general cycle construction
and sequence characterisation are on paper. See [stationary lock tails](LOCK_TAIL.md).

[Ergodic and mixing extensions](LOCK_MIX.md) remove the permanent component and identify when the shortest possible duration cap forces an observable clock.
