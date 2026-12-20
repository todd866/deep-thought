# How feedback scales with the number of possible locations

A single positive unit pulse may be at any of N known sites, or the whole
array may be silent. The observer only has to decide presence. Each linear
probe has squared weights summing to at most one and each reply has arbitrary
absolute error at most ε. Both strategies may use positive and negative
weights. The sites may be labelled in coordinates following known motion.

## The same task at 10% error

| Readings | Fixed capacity | Adaptive capacity |
| ---: | ---: | ---: |
| 1 | 24 | 24 |
| 2 | 48 | 60 |
| 3 | 72 | 109 |
| 21 | 504 | 991 |
| 22 | 528 | 1,040 |
| 42 | 1,008 | 2,020 |

For 1,000 sites the exact minimum falls from 42 to 22. Fixed capacity is
24d. Adaptive capacity is 60 + 49(d−2) from the second reading onward.
At the same error tolerance the ratio approaches 49/24. This comparison
holds polarity fixed. [Earlier pulse search](MOMENT_SEARCH.md) also
required identifying an unknown sign and disallowed subtraction.

## Exact recursion

Start with capacity zero at zero readings. If the remaining readings can
handle K sites, one additional first probe can handle N exactly when

    [2 max(N−K,0) + 2 max(N−2K,0)] ε² < 1.

This is a strict test. A response at the error boundary remains ambiguous.
For example at K = 60 and N = 109, assign 49 sites weight +0.101 and
49 weight −0.101. Leave 11 at zero. The squared sum is 0.999698. If
the first reply is compatible with silence, its sign eliminates at least
one group. At most 60 candidates remain. This strategy only needs the
sign to choose the next branch once silence is still possible.

## Why no adaptive strategy does better

A reply outside the silence interval establishes presence. Inside it,
retain all sites whose predicted reading lies within ε of the reply.
An empty set establishes silence. This is the decision tree in Lean's
`Can`. Queries can vary arbitrarily with the surviving branch. We count
only weights on surviving sites because the others can be set to zero.

For K < N ≤ 2K, sort the weights. Pair ranks i and i+K for each of the
first N−K ranks. These pairs are disjoint. If any pair spent at most
2ε² in squared weights, its midpoint would be compatible with silence,
both endpoints and all intermediate ranks. That leaves at least K+1
sites. Conversely N−K positive and N−K negative weights just above ε in
magnitude suffice, with the other weights zero.

For N > 2K, the two possible replies +ε and −ε together cover all sites
of weight magnitude at most 2ε. At least N−2K sites must therefore spend
more than 4ε² each. Remove that many and apply the pair bound to the
remaining 2K. The matching construction gives the extra sites weight
just above 2ε and uses K pairs of opposite weak weights.

For fixed probes every site needs a weight of magnitude strictly above
2ε somewhere, or a midpoint transcript could mimic silence. At ε = 0.1
each probe can cover at most 24 sites. Groups of 24 at weight 0.201 work.

[ProbeScale.lean](ProbeScale.lean) formalises the recursion, construction,
lower bounds and counts. Run `sh atlas/check-probe-scale.sh` for verification.
The model charges per reading and imposes no spatial or processing cost.
