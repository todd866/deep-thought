# Six hidden sites can conceal triangles at every record length

In the [uniform legal-site model](METRIC_LAW.md), the five-site identification result fails at six. Take two visible sites A and B. Both touch every hidden site and do not touch each other. Compare two hidden graphs on six vertices.

* A triangular prism consists of two triangles linked by a matching.
* The complete bipartite graph K₃,₃ connects each vertex in one group of three to all three in the other group. It contains no triangles.

Both hidden graphs have degree three at every site. They differ even in whether a hidden triangle exists. Yet **every finite A/B/H word has exactly the same probability and the same number of labelled realisations from zero**. H records a successful hidden update without its identity. This includes the timing of every visible event in units of successful updates. No amount of repetition of this observation protocol can distinguish the pair.

## Why a finite check suffices

Legal count vectors differ by at most one across each edge. The full graph has diameter two, so subtracting the minimum leaves only entries 0, 1 and 2. The allowed moves depend only on differences. Subtraction therefore preserves the next labelled choices and their normalised successors at every step. It does not change the initial state.

The [certificate](metric_bisim.json) gives a class number for each normalised state in each network. Digits are the six hidden counts followed by A and B. Both zero states map to the same class. Within every class the multiset of pairs (emitted letter, successor class) agrees exactly, including multiplicity. There are 281 states and 1,088 labelled moves per network, with 44 common classes.

[MetricBisim.lean](MetricBisim.lean) proves that this multiset condition preserves scores for every finite word by induction on the word. Unit weights count paths. Weighting each choice by the reciprocal of the number of enabled sites gives uniform scheduling. The theorem allows weights depending symmetrically on the available labels.

The concrete certificate is checked in Python. The generator explores reachable states by the local minimum rule. The verifier separately enumerates all normalised count vectors, checks every edge constraint after each candidate increment, and compares the complete transition multisets. Lean proves the general implication from the certificate condition. It does not check the JSON or the reduction to normalised states.

## When the first differences become possible

For n ≥ 2, all wirings have identical prefix probabilities through length n+2. Until both visible sites fire, hidden sites cannot repeat. Their eligibility depends only on which have fired. Once both visible sites have fired once, no further visible event can occur until all n hidden sites have fired at least once. Before length n+2 any remaining letters in this phase must be H. If one visible site fires twice before the other fires, that already requires n hidden events and uses the entire length budget.

At length n+3 the probability of AB followed by n hidden events then A strictly increases when a missing edge is added. The n hidden events must visit all sites once. At each intermediate stage the eligible first visits stay fixed and adding an edge can only suppress competing repeats. For a strict change, leave one endpoint of the new edge for last. The other endpoint was eligible to repeat before adding the edge and now cannot. Every first-visit permutation has positive probability. This proves a threshold for detecting some differences, not for identifying every graph.

The following finite enumeration compares the single word and a family that allows some first visits before AB. With k hidden sites still unvisited just after B, the pending set is uniform among k-subsets. For each k the script sums the probabilities of visiting every pending site before a repeat, over all those subsets. Normalisation depends only on n and k. The k-vector is a statistic, not a claim about every longer observation.

| Hidden sites | Unlabelled graphs | Distinct single-word probabilities | Distinct k-vectors |
|---|---:|---:|---:|
| 5 | 34 | 34 | 34 |
| 6 | 156 | 152 | 153 |
| 7 | 1,044 | 1,013 | 1,016 |

The threshold argument is on paper. The all-length certificate is stronger than matching these finite statistics. It concerns the specified observation and scheduler. Revealing hidden identities, changing the initial condition or using wiring-dependent weights could change the experiment.

## Reproduction

* `sh atlas/check-metric-bisim.sh` checks the four generic Lean theorems and their axioms.
* `python3 -B atlas/check_metric_bisim.py` regenerates the classes in memory, verifies every transition and compares the stored certificate.
* `python3 -B atlas/check_metric_threshold.py` generates simple graphs up to relabelling through seven sites and computes exact integer-scaled statistics by subset recursion.
