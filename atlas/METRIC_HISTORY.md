# Identical visible histories, exponentially different activity

[MetricHistory.lean](MetricHistory.lean) generalises the [chain order](RING_CONE.md) to any finite space with integer distances. Two observation sites at opposite corners of a Boolean cube admit exactly the same count histories as the endpoints of a line of the same diameter. The number of updates behind a particular history can nevertheless differ exponentially.

## What is observed

Each site starts at zero. One successful event increments one site's count by one. Every pair of counts must differ by at most the distance between their sites. For graph distances it suffices to check edges because differences telescope along paths. The observer records counts at selected sites and can omit arbitrarily many hidden events between snapshots. The model does not supply elapsed time, a scheduler distribution, fairness, or physical amplitudes.

A history starts at zero and lists successive snapshots. A finite history can be padded by repeats. If each snapshot adds exactly one visible event, monotonicity forbids any other visible increments between snapshots. Thus the result covers the complete visible event order as well as coarse observations.

## Classification

The set of all possible count histories determines exactly the distances between observed sites. For each snapshot v, assign hidden site z the largest of zero and all values v(i) − distance(i,z) over observed i. This is the least legal extension. Extending successive snapshots this way preserves their pointwise order. The reach theorem proves every pair of ordered legal states is connected by individual legal updates. At each step a lowest site among those still needing progress can advance.

Conversely the full distance profile from any one site is reachable. Observing that profile attains the largest possible lead of each other site over the chosen site. This recovers the restricted metric from the family of histories. One particular history generally does not identify it.

## The cost of the same record

For a line of length n and a Boolean cube of dimension n with Hamming distance, the two observed sites have distance n. Consider the attainable record in which one stays at zero and the other reaches n. Every intermediate site lies on a shortest path between the endpoints, forcing its count to equal its distance from the zero endpoint. Pairing complementary sites gives an average of n/2 updates per site. Each successful event contributes one to the sum.

| Dimension or length | Line updates | Cube updates |
|---|---:|---:|
| 3 | 6 | 12 |
| 10 | 55 | 5,120 |
| 20 | 210 | 10,485,760 |
| n | n(n+1)/2 | n 2ⁿ/2 |

These totals include the n visible updates. Subtract n for hidden activity. The extra work reflects the larger population of sites. Nothing here identifies thermodynamic cost, computational speed, or physical spacetime dimension.

## Verification

Run `sh atlas/check-metric-history.sh` for 18 Lean theorems and the axiom audit. Run `python3 -B atlas/check_metric_history.py` for exhaustive edge-based exploration through seven visible events at dimensions one through three. It compares both graphs with a direct enumeration of the possible words and checks the forced totals. The general equivalence and mass formulas are proved in Lean.
