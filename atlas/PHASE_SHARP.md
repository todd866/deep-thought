# A sharp limit on the growth of a record

In the [drift and jitter model](PHASE_SPACING.md), suppose k ≥ 1 bits
suffice for exact input recovery given the first reports. Move each sorted
report by at most the jitter radius d, keeping both lists in the model's
central region. **Then 2k − 1 extra bits suffice for the new list.**

For every k ≥ 2, this bound is attained with distinct reports and
arbitrarily small positive displacements. With 1,001 reports the minimum
can rise from 501 to 1,001 bits. These are worst-case fixed-length
budgets for the hidden input given the reports. They do not measure
entropy under a probability distribution.

## Why the bound holds

Use the [strict distance graph](PHASE_NERVE.md) on reports, with an edge
when distance is strictly below 2d. The number M of cliques, including the
empty clique, sets the exact budget through M ≤ 2^k.

A nonempty new clique spans less than 4d in the old coordinates.
Starting at its old minimum u, split the members into [u,u+2d) and
[u+2d,u+4d). Both parts are old cliques. The first is nonempty and
the parts are disjoint, so they are distinct even if the second is empty.
Their unordered pair recovers the new clique by union. Count the new
empty clique separately. This gives

    M_new ≤ 1 + M(M−1)/2 ≤ 2^(2k−1).

[PhaseSplit.lean](PhaseSplit.lean) proves the pair cover and the budget
bound under the same hypotheses as the spacing theorem. Its local
bound is stronger for sparse changes. If each report gains at most one
later neighbour, the budget increases by at most one bit, even when
many rows change. The model allows simultaneous changes across rows.

## How to attain it

Set d = 17/400 and m = k−1. For any 0 < δ ≤ 1/50 use two groups
of m points. Give point i, numbered from 0 through 2m−1, a ramp
iδ/(2m). Add 2d to each point in the second group. Add one isolated
point at 4d+δ. Move just the second group left by δ.

| Configuration | Cliques including empty | Minimum bits |
| --- | ---: | ---: |
| Two separate groups and the isolated point | 2^(m+1) | m+1 |
| One joined group and the isolated point | 2^(2m)+1 | 2m+1 |

The ramp makes all reports distinct. Before the move all cross-group
distances exceed 2d. Afterwards even the widest pair in the joined
group is closer than 2d. The isolated point adds one singleton clique
to both counts, pushing the second count past a power of two.

[PhaseRamp.lean](PhaseRamp.lean) verifies the strictly increasing
construction and [PhaseSharp.lean](PhaseSharp.lean) proves the exact
budgets. The initial spacing depends on δ. This is a family of close
pairs, not a claim that every fixed configuration is unstable.

Run the three scripts `sh atlas/check-phase-split.sh`,
`sh atlas/check-phase-ramp.sh`, `sh atlas/check-phase-sharp.sh` and
the suite `sh atlas/check-tests.sh` from the repository root.
