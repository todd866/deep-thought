# Independent starts change the cost of detecting a hidden loop

The [single-record experiment](ARROW_BLIND.md) needs roughly P bits to
distinguish the stationary fair word source from every unknown loop of
period at most P. Now take r independent clean clips of equal length n.
Under the loop hypothesis each starts at a fresh uniform phase of **the same
loop**. Under the reference each is an independent stationary sample.

At fixed worst-case success 90% with equal prior odds, the optimal total
number of observed bits over equal-length designs is **Θ(√(P log P))**.
The cost of obtaining independent starts is excluded. A single trajectory
cut into adjacent pieces does not satisfy this assumption.

## An obstruction from disjoint pieces

Let m = floor(P/12) ≥ 1 and h = 1+ceil((n−1)/11) ≤ m. Take a circular list
of m words, each A or B as in [Arrow Period](ARROW_PERIOD.md). Give each
ordered list prior weight proportional to Lʳ, where L is its total bit
length. Conditional on the list, sample r independent uniform bit offsets.
The weight cancels the factor L⁻ʳ. Thus every joint configuration of a list
and valid offsets has equal mass. This prior is only a device for proving
a worst-case bound.

Each clip needs at most h words counting its starting word. Condition on
any fixed starting word indices whose h-word intervals are disjoint.
Counting configurations now factors over these intervals. Within each
interval the starting word gets one count per possible offset and each
subsequent word is fair. This is exactly stationary sampling, independently
for all r clips. The same holds after forgetting the indices.

For a fixed loop and first index, a second interval overlaps only for at
most 2h−1 starting indices, each of probability at most 12/(11m). Hence
the mixture differs from the independent reference in total variation by
at most

    δ = min(1, choose(r,2) × (2h−1) × 12/(11m)).

If disjointness is impossible the bound is trivial. Every test therefore
has some loop against which equal-prior success is at most (1+δ)/2.
Constant advantage requires r²n = Ω(P). When h > m the clip length alone
already costs Ω(P). Moreover n must be Ω(log P), since below that scale a
[single matching loop](ARROW_PERIOD.md) gives exactly the reference law
under arbitrarily many independent starts. Together these bounds give the
claimed lower order for rn.

## The matching test

Take n = 2k, k ≥ 12. Declare a loop if any clip's first k bits match a
length-k substring at offset 0 through k−1 of any other clip.

Partition the loop into q = ceil(P/k) bins of at most k successive phases,
padding with empty bins. Two starts in the same bin guarantee a match.
For r ≤ q the probability of no shared bin is at most

    ∏_{j=0}^{r−1} (1−j/q) ≤ exp(−r(r−1)/(2q)).

Indeed the distinct-bin probability is r! times the elementary symmetric
polynomial of the bin masses. Holding the sum of two masses fixed, replacing
them by their mean can only increase it since the product coefficient is
nonnegative. Among maximisers choose one minimising the sum of squares.
It must be uniform. When r > q a shared bin is certain.

Under the reference any fixed k-bit string has probability at most
2^(−floor((k−12)/12)). After conditioning on the current word and offset,
at most twelve initial bits remain before fresh prefix-free words start.
Independence across clips and a union bound give false alarm probability

    r(r−1) k × 2^(−floor((k−12)/12)).

For example choose k = 24 ceil(log₂ P) and r = ceil(4√q)+1. The loop miss
probability is at most exp(−8), and the false alarm bound tends to zero.
This proves the upper order. The test uses no knowledge of the loop contents.

## A 100-bit phase budget

With P = 2¹⁰⁰ and n = 3072, at r = 2⁴¹ the lower construction gives δ < 0.015,
so no test guarantees even 50.75% success. At r = 2⁴⁷ the overlap test has
loop miss probability below exp(−11) and false alarm below one in a million.
These are bounds, not a claim of an exact threshold.

[Lean](ArrowResample.lean) checks mixture arithmetic, pair smoothing, overlap
indices, coverage arithmetic and the integer comparisons. [Audit](check-arrow-resample.sh).
[Tests](test_arrow_resample.py) count the conditional laws exactly in three
small experiments and check the overlap and numerical examples. The general
probability, minimax and asymptotic arguments remain on paper.

[Timed sparse observations](ARROW_SPARSE.md) use one trajectory and count skipped ticks instead of drawing independent phases.
