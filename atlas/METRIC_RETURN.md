# One comparison changes what can be learned

The [triangular prism and K₃,₃](METRIC_BISIM.md) have the same A/B/H record probabilities at every length. Here we keep the same dynamics, initial state and uniform choice among legal sites. Add one Boolean observation per run. Did updates one and eight come from the same site?

| Observation from a fresh start | K₃,₃ | Prism |
|---|---:|---:|
| Same site at updates 1 and 8 | 43/504 | 41/504 |
| Same hidden site at updates 1 and 8 | 17/252 | 16/252 |
| One preselected hidden site fired at both | 17/1512 | 16/1512 |

The first difference is 1/252, about 0.397 percentage points. A single outcome is possible in both networks. Repeated trials with a common initial state could distinguish the laws. The extra bit describes the **output** of a comparison. Performing it requires some means of recognising a returning participant. It cannot be calculated from the old anonymous record.

## Why eight?

Give each newly seen hidden site a nickname in order of first appearance. Keep the names A and B for the visible sites. Direct enumeration gives identical probabilities for every such record through update seven, including 176 possible records of length seven. This keeps all equality relationships within the run. No statistic of this seven-update record can distinguish the two laws. At eight updates even the first-versus-last comparison suffices. Separately, a binary record marking whether a fixed hidden site fired at each update first differs at length eight as well.

## An independent calculation

Every site has at least five neighbours, all of whom must fire before that site can repeat. Thus the first six sites are sampled uniformly without replacement. Conditional on the unordered missing pair i,j, the first site is uniform among the other six and the current counts no longer depend on their order.

Let q(i) count the other sites not adjacent to i, b equal one when i and j are nonadjacent and zero otherwise, and c count their common non-neighbours. At update seven the two missing sites and those c common non-neighbours are eligible. Here c is at most one. If a common non-neighbour fires, only the two missing sites can fire at update eight, precluding a return to the first site.

If j fires seventh, the eighth choice is uniform among i and its q(i) non-neighbours. Exactly q(i)−b of these could have fired first. Interchanging i and j accounts for the other branch. The conditional probability of a return is

    [(q(i)−b)/(1+q(i)) + (q(j)−b)/(1+q(j))] / [6(2+c)].

[MetricReturn.lean](MetricReturn.lean) checks both graph definitions against the needed non-neighbour bounds and computes the exact rational averages of this expression over all 28 pairs. The reduction to the expression is the argument above. The full forward enumeration separately checks probabilities from legal increments without using the formula or the previous state partition.

## Reproduction

* `sh atlas/check-metric-return.sh` audits six Lean theorems.
* `python3 -B atlas/check_metric_return.py` enumerates all labelled paths through eight events with integer probability weights and checks both observation schemes.
