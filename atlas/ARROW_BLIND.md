# Knowing the program changes the observation cost exponentially

Observe one stationary N-bit clip. The reference is the [fair word source](ARROW_TWIN.md).
The alternative is one deterministic loop of unknown period at most P, with
uniform initial phase. The observer knows P. Does one test work against
**every** loop? With equal prior odds against each possible opponent,

* At N ≤ P−10 no test has worst-case success above 1/2.
* At N ≥ P+156 a single test accepts every loop as periodic and misclassifies
  the reference with probability at most 24/4096, below 0.6%.

By contrast, [when told which loop to test](ARROW_BUDGET.md), a clip of
length about 11.5 log₂ P suffices asymptotically at fixed error (with a
square-root correction). The blind threshold is P plus a bounded offset.
The comparison counts observations. It puts no limit on observer computation.

## Lower bound by closing an open path

Move the common leading zero of 0M and 01M to the end of the preceding
word, M = 1011100010. The same stationary sequence now reads M0 or 1M0.
Use a countdown with states 1 through 12, emitting the bit indexed from
the right in 1M0. At state 1 restart with equal probability at 11 or 12,
otherwise decrement. Write T for its transition matrix. Stationary weights
π are 2/23 at states 1 through 11 and 1/23 at 12, by incoming balance.

The key identity for every start i and end j is

    (I + 2T + 2T² + … + 2T¹¹)[i,j] = 23 π(j).

Count the initial position once and the next eleven positions along both
restart choices. At most one restart occurs. Starting at i, lower states
are visited twice on descent. For i ≤ 11 the restart paths cover 11 down
to i and 12 down to i+1. Together with the initial position this gives two
visits per state except one at 12. For i = 12 both paths simply descend.

For N ≥ 2, assign weight to every rooted closed walk of length L = N−1+t
for t from 0 to 11. Multiply its edge probabilities around the loop by
1/23 for t = 0 and 2/23 otherwise. Fix any open N-state path from j to i
with transition product q. Summing weights of its possible closures gives
exactly q π(j) by the identity, including the zero-step closure. This is
the stationary path probability, so the weights sum to one. Emitting bits
preserves equality. Rotation preserves weight, hence grouping rotations
gives a mixture of uniform-phase loops even for repeated shorter cycles.
All these loops use legal words and retain the one-error playback guarantee.

Thus the reference law lies in the convex hull of loop laws of periods at
most N+10. For any randomised test its acceptance probability on the
reference is the weighted average on those loops. At least one loop makes
its equal-prior success at most half. A coin toss attains half. For N = 1
mix the two constant bits instead. This is a worst-case statement about
one clip. The mixture is a proof device. It does not give an individual
short loop with the same law, or cover repeated samples from one fixed loop.

## Upper bound by searching for any period

Declare periodic if some d from 1 to P satisfies w[d:] = w[:-d]. For fixed
d the first d bits determine all remaining s = N−d bits under this condition,
even when the two substrings overlap. Condition on the reference history
through the prefix and the current word and offset. At most twelve bits
of the current word remain. The next floor((s−12)/12) complete fresh words
must match predetermined bits when s ≥ 12. The two words are prefix-free,
so the probability is at most 2^(-floor((s−12)/12)). Conditioning here uses
the original 0M and 01M encoding with independent choices at boundaries.

For N ≥ P+12+12b, summing over d gives at most 12 times the geometric tail
starting at 2^(-b), or 24 × 2^(-b). Take b = 12. No independence across
period tests is required. The bound assumes a clean clip.

[Lean](ArrowBlind.lean) checks the countdown counts, period budget, closure
arithmetic and averaging obstruction. [Audit](check-arrow-blind.sh).
[Tests](test_arrow_blind.py) independently compare exact histograms from
word cycles and open clips at 54 horizons, check overlap prediction and
verify the numerical bound. The path decomposition, minimax interpretation
and probabilistic upper bound are paper arguments.

[Independent starts on the same loop](ARROW_RESAMPLE.md) reduce the optimal total number of observed bits to order √(P log P) for equal-length clips.
