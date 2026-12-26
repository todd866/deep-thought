# A reliable arrow without a periodic clock

In the [one-error playback problem](ARROW_REPAIR.md), every stationary binary
source that works at ten observations has an eleven-phase clock. **Eleven
observations suffice for a mixing source.** This is the sharp minimum for
a stationary source with no nontrivial periodic factor.

More strongly, even under the eleven-observation reliability guarantee,
no finite amount of clean observation uniformly distinguishes the presence
of a periodic factor from its absence.

## Change one rule

Write M = 1011100010. Concatenate independent words

| Word | Probability | Length |
| --- | ---: | ---: |
| 0M | (1−p)/2 | 11 |
| 1M | (1−p)/2 | 11 |
| 01M | p | 12 |

At p = 0 this is the previous clock with a fair bit in each writable slot.
For 0 < p < 1, an occasional longer word moves the subsequent clock phase
by one step. Each M returns for the first time at the end of the next word.
All joins have the same ten-bit suffix, so the three routes exhaust the
possible eleven-bit clips. Their 30 distinct clips have Hamming distance
at least three from every reversed clip. One substitution cannot confuse
the orientations. The same decoder works for all these p.

Give each position in word w stationary mass Pr(w)/(11+p). At the last
position choose a fresh word, otherwise advance. Incoming mass balances
at each position. For positive p below one this finite chain is irreducible.
The state at the first position of 0M can return in 11 steps or in 23 steps
(via 01M), so the period is one. Equivalently after completing its own word
it can insert any sum of 11s and 12s before returning, covering all additional
lengths from 110 on. Finite irreducible aperiodic chains are mixing. The
visible bits inherit mixing, which excludes any measurable phase advancing
modulo d > 1. Such a phase would have uniform probability 1/d at zero and
joint probability 1/d at all lags divisible by d, instead of tending to 1/d².

The shift on two-sided stationary histories is still invertible. This is
a statement about an observable phase and a playback test under a known
orientation convention. The model assumes ordered updates.

## Finite records can conceal the difference

Write Pₚⁿ for the stationary law of n consecutive clean bits. For n ≥ 1 put
k = ceil((n−1)/11). Then

    TV(P₀ⁿ, Pₚⁿ) ≤ 1 − 11(1−p)^(k+1)/(11+p).

With probability 11(1−p)/(11+p) the stationary initial word is short.
Conditional on this event its identity and position have exactly the p = 0
law. Require the next k words also to be short. These cover the record even
when it starts on the last bit of a word. Conditional on success the entire
record has the old law, giving the displayed mixture bound.

For any fixed n the upper bound tends to zero as p tends to zero. A test
with equal prior odds has success at most (1+TV)/2. Thus no fixed sample
size gives a uniform advantage over guessing across arbitrarily rare slips.
For example at p = 10⁻⁶ even 10,000 clean bits give success below 50.046%.

For each fixed positive p the distinction eventually becomes clear. Two
markers starting twelve steps apart are impossible at p = 0. At a specified
start their probability is p/(11+p), by stationary word flux. Independent
word choices almost surely produce such a pair eventually. Consequently
the total variation tends to one as n grows for fixed p. The order of
limits matters.

[Lean](ArrowSlip.lean) checks first returns, reversal separation, the
one-error implication and return-length arithmetic. [Audit](check-arrow-slip.sh).
[Exact tests](test_arrow_slip.py) check stationary marginals, actual corrupted
words, ten-bit failure, marker-pair frequency and finite-law bounds. The
mixing, coupling and testing deductions are on paper.

[Exact finite agreement](ARROW_TWIN.md) replaces closeness by equality at any prescribed horizon using a reversible choice register.
