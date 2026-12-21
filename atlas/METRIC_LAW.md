# Eight events reveal a statistical difference

Use the [two visible sites and anonymous hidden group](METRIC_BALANCE.md), starting from zero. At each update choose uniformly among all currently legal sites. Record A or B for a visible site and H for any hidden site. This scheduling assumption is essential.

## A finite surprise

With five hidden sites, all 1,024 labelled simple graphs fall into 34 classes up to relabelling. Their exact distributions on words of every length through seven coincide. At length eight, the probability of **ABHHHHHA** takes 34 distinct values. Consequently the exact probability of this single word identifies the hidden graph up to relabelling within this family. Every graph still admits the word. One occurrence cannot identify a graph.

The probabilities range from 4/30,625 to 1/294. The closest pair differs by 1/211,680. Empirical identification would require many trials from the specified initial condition and a justified scheduler. For instance a five-vertex path gives 29/40,320 and a triangle plus an isolated edge gives 137/176,400. These graphs have the same degree counts.

The exhaustive computation propagates integer probability weights with denominator 420 per update, covering every possible number of legal sites from one to seven. A second calculation uses rational arithmetic. After AB the five hidden updates must each visit a different site for A to be possible again. With pending set S, there are |S| eligible first visits and one eligible repeat for every visited site with no neighbour in S. Repeats have zero chance of finishing this word. Sum the continuation probabilities over first visits and divide by the full eligible count. Once S is empty the final A has probability 1/7. Both calculations agree. This finite result is computational, and no claim of completeness for larger graphs follows.

## A general inversion for degree counts

For n positive, condition on n−1 H events followed by A then B. The first n−1 hidden visits must be distinct, since neither visible site has advanced. The prefix leaves a uniformly distributed missing site j. Both visible sites are now blocked until j fires.

If j has m other hidden non-neighbours, only j and those m sites are eligible. Each repeat removes that site from eligibility until j fires. The number r of repeats before j is uniform from 0 to m. Once j fires, there are n−r eligible hidden sites and two eligible visible sites. Each further hidden event removes one eligible hidden site. Stop at the next visible event.

Let h(m) count sites with m other hidden non-neighbours. Let s be the total number of hidden events in this wait minus one. For 0 ≤ s ≤ n the probabilities satisfy

    q(r) = Σ_{m≥r} h(m) / [n(m+1)]
    p(s) = 2(n+1−s) Σ_{r=0}^s q(r) / [(n+2−r)(n+1−r)].

Dividing p by its leading factor and taking a first difference recovers q after rescaling. A second difference gives h(m) = n(m+1)[q(m)−q(m+1)]. The hidden degree is n−1−m.

[MetricLaw.lean](MetricLaw.lean) proves the two waiting recursions give this formula and proves exact inversion. The reduction from the graph scheduler to the recursions is the argument above. Independent state enumeration checks it for every labelled graph through five hidden sites. This statistic recovers degree counts, which need not specify the graph.

## Reproduction

* `sh atlas/check-metric-law.sh` audits 11 Lean theorems.
* `python3 -B atlas/check_metric_law.py` tests all 1,099 labelled graphs for n from one through five and finds the path versus triangle-plus-edge witness.
* `python3 -B atlas/check_metric_words.py` enumerates vertex permutations, compares all anonymous word probabilities through eight updates, and independently evaluates ABHHHHHA by the pending-set recursion.
