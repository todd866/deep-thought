# What an observer must remember before committing to a direction

The [offline playback test](ARROW_RATE.md) can inspect the entire record.
Give the observer r live states instead, plus two permanent decisions.
At each reading it sees one bit and uses a fixed transition rule with fresh
private randomness. It must decide almost surely in both directions.
There is no outside stop signal, readable input history or free clock.
Assume equal priors and the [six-cycle model](PARITY_ARROW.md) with
M ≥ 2 and 0 < u = |1−2p|^M < 1. Put L = (1+u)/(1−u).

**Every such observer has error at least 1/(1+L^(2r)), regardless of
how long it waits.** For fixed M and noise, the optimal number of live
states for error ε grows as Θ(log(1/ε)). The corresponding register
width grows as Θ(log log(1/ε)) bits, with program description excluded.
The proof below gives order bounds. The constants need not be optimal.

## Compare two hidden origins

Pair every forward origin with a reversed one having the same block
boundaries and a reflected cycle differing at exactly two positions in
six. This is a bijection by using the same reflection of the cycle index
for every phase. A possible initial incomplete block consists of fair bits
under either law. Condition on this common prefix and the observer's
random start and prefix decisions. Early decisions have conditional error
one half. Otherwise both observers begin the comparison in the same state.

For the proof only, group the rest into successive six-block periods.
These are independent and identically distributed given the paired
origin. For any raw period the two likelihoods have ratio between
L⁻² and L² because only two parity factors differ. Hence the period
transition probabilities, including decisions partway through, satisfy
the same two inequalities after summing over inputs and private coins.
Discard unreachable states. Full support makes reachability common and
almost-sure absorption holds from every remaining state.

## A finite forest argument

For each live state choose one outgoing edge with its transition
probability. Keep assignments with every path ending at a decision,
weighted by the product of all chosen probabilities. The total Z is
positive since each state can choose an edge shortening a path to a
decision. The fraction of weight ending at plus from i equals the
probability of ultimately deciding plus from i.

To verify this identity, add an independent extra outgoing edge i → j.
Compare the plus indicators for the roots of i and j. They agree if
the path from j visits i. Otherwise exchange the extra edge with the
chosen edge at i. This preserves weight and validity and reverses the
difference of the indicators. Their expectations therefore agree, giving
the first-step equations with the decision boundary values. Iteration
until absorption gives uniqueness.

Each forest has at most r factors. Its weights in the two experiments
differ by a ratio at most K = L^(2r) in either direction. Write a and b
for the two conditional error probabilities, U and V for total weights.
Comparing the same decision forests gives

    (1−a)U ≤ K bV,       (1−b)V ≤ K aU.

Multiplication cancels both normalisers. With e = (a+b)/2 we obtain
1 ≤ 2e+(K²−1)ab ≤ 2e+(K²−1)e², so e ≥ 1/(1+K).
Averaging over the paired origins and all common initial choices preserves
the bound. The observer never needs to see the grouping used in the proof.

## A reader with a finite counter

Start at score zero. Before each trial skip a fresh uniform random number
of readings from 0 through 6M−1. Read 4M bits, multiplying signs in the
first, second and fourth groups of M. Correct the sign for negative
channel contrast if required. Add that ±1 result to the score. At ±h
commit permanently to the indicated direction. Otherwise ignore M more
readings before the next random skip.

The gap prevents reuse of any source block. Conditional on the hidden
origin and earlier trials, the new random skip samples every joint phase
uniformly. The [three-block calculation](PARITY_ARROW.md) therefore gives
independent votes with correct probability (1+μ)/2 for μ = 2u³/(3M).
They have odds W = (1+μ)/(1−μ). Absorption is almost sure since any
2h successive correct votes suffice. In coordinates pointing towards
the correct decision, W raised to the negative score has constant
conditional expectation. Stop at the barriers, using bounded convergence
since the stopped scores are bounded. Solving for the error gives
1/(1+W^h). Equivalently this follows from the two-boundary recurrence.

There are 2h−1 live scores. Per score allow 6M−1 positive skip counts,
8M position and sign pairs, and M gap counts. Zero skip enters the read
state directly. The initial law and last gap transition sample the skip.
Thus (15M−1)(2h−1) states suffice. This deliberately simple construction
trades efficiency for an explicit implementation.

At p = 1/2 there is no signal. At zero noise the full-support comparison
fails. The result concerns irreversible commitments in a mathematical
reader. It assumes an ordered input and gives no physical erasure cost.

## Evidence

[Lean](ArrowCommit.lean) checks forest weight comparison, elimination of
the normalisers, the error inequality and the counter recurrence.
The probabilistic reductions and forest identity are on paper.
[Audit](check-arrow-commit.sh). [Exact tests](test_arrow_commit.py)
check the forest equations, two-state biased-bit readers, period ratios
and integer thresholds. [Calculator](arrow_commit.py) uses exact rational
powers and is intended for moderate thresholds.

[Unordered records](UNORDERED_CLOCK.md) asks when the record geometry itself determines betweenness.
