# One round hides all current detail except the loop parities

Fix a permutation wiring of N drivers with C loops. Hold the current
column a fixed and enumerate all 2^N possible incoming columns b.
For each proposed next column y the [pairwise gates](PHASE_PAIR_LATCH.md)
give the following exact count.

| Output | Number of incoming columns |
| --- | ---: |
| Same parity as a on every loop | 2^C |
| Any loop parity differs | 0 |

[PhaseOneStep.lean](PhaseOneStep.lean) proves this for arbitrary finite
permutations. The theorem `indistinguishable` shows that two initial
columns have identical output counts exactly when their loop parities
match.

## Why the count is exact

Write d = b − a in arithmetic modulo two. The change at driver i is
d(i) − d(σ(i)). Adding two change patterns gives another permitted
change. Consequently the set reachable in one step is invariant under
all further changes with the same wiring. The [classification of
invariants](PHASE_REWIRE.md) implies that this set includes every column
with the same loop parities.

Two incoming columns produce the same output exactly when their
difference is constant around each loop. Independently complementing
the incoming bits of any selection of whole loops gives all the
possibilities. The Lean equivalence `fiber` constructs this bijection.

## What an observer learns

If the incoming column is uniform conditional on the current column,
each compatible next column has probability 2^(C−N). For a ring of
eight drivers, each of the 128 compatible patterns occurs with
probability 1/128. Two starting patterns of equal parity induce the
same distribution after one round. Their individual outputs can differ
when fed the same incoming bits.

The equal probabilities depend on the stated sampling assumption.
The full update is reversible. The observer sees only the new current
column, so this calculation establishes no physical erasure or heat cost.

Run `sh atlas/check-phase-one-step.sh` and
`python3 -B -m unittest atlas.test_phase_one_step`. The independent test
enumerates the original gates on all pairs of input columns and all
permutation wirings through five drivers.

## Fresh inputs and repeated inputs

[PhaseMixing.lean](PhaseMixing.lean) counts all sequences of incoming
columns for any finite list of permutation wirings. At each round the
next untouched column becomes the input. The theorem `law` says every
final column matching the initial parity in each connected component
of the union graph has the same number of input sequences. The theorem
`support` rules out every other final column. Under fresh independent
uniform inputs the final distribution therefore depends only on these
components, including when interactions are reordered or repeated.

A different result holds when the same incoming pattern b repeats.
The difference from b travels one link per round. Whenever the fixed
permutation returns to the identity, the entire starting column returns
as well (`transport` and `returnColumn`). On an N-driver ring this takes
at most N rounds. Choosing b uniformly once gives the same single-round
input marginals as fresh sampling. Temporal correlations alone change
the outcome. This restricted input family falls outside the universal
return condition in [the cycle theorem](PHASE_REWIRE.md).

Run `sh atlas/check-phase-mixing.sh` and
`python3 -B -m unittest atlas.test_phase_mixing`.

### Biological comparison

[Durant and colleagues (2017)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5443973/)
reported planarians with normal anatomy and altered bioelectric patterns
whose later regeneration could differ. The common question is whether
a present observation suffices to predict a response. The experiment
does not establish a reversible binary network or the mathematical
return mechanism above.

## What every incomplete temporal record can miss

[PhaseTemporalMask.lean](PhaseTemporalMask.lean) fixes a wiring σ and k
rounds. Reindex each incoming column t by the inverse of σ^(t+1), with t
starting at zero. Call the resulting columns u. In this rotating frame
the final column is the starting column plus the neighbour difference
of the sum of all u, modulo two. Rotate the answer forward by σ^k to
recover the actual output.

For a prescribed sum, every choice of all but one input column admits
exactly one completion. Thus uniform sampling within each fixed-sum
class gives the same marginal on every proper subset of times.
Different sums can still force different final outputs. For any desired
output in the rotating frame with the correct cycle parities, one can
choose such a sum. Distinct outcomes require at least one nontrivial
cycle. The construction assumes deliberately correlated inputs.

Run `sh atlas/check-phase-temporal-mask.sh` for the response formula,
unique completion, and realisation on the two-sided driver histories.
