# The hole survives every single-point count

For each positive dimension D, take two configurations of 2D+4 labelled
points in 2D+4 coordinates. Pick any one label. For every group size
and every positive window radius, the number of fitting groups containing
that label agrees between configurations. The total counts agree too.

Yet for every radius in (1/2, 1] the first configuration has a nonzero
mod-two homology class in dimension D. The second has no nonzero cycle
in that degree. [The combined Lean theorem](PhasePath.lean) is `contrast`.

## The six-point case

The square uses edges 12, 23, 34, 14, with the separate edge 05.
The path uses 01, 12, 23, 34, 45. In each graph labels 0 and 5 have
one neighbour and labels 1 through 4 have two. Neither graph has a
triangle. The square is a closed loop. In the path, the first vertex
used by any nonempty collection of edges has an uncancelled boundary.

Two subset permutations suffice. Pair edges 14 and 05 with 01 and 45
respectively, or reverse those pairings. Swap each paired subset in
both directions and fix every other subset. For any selected label we
can choose one permutation preserving its membership in every subset.
That same permutation works at every radius. This improves on the
[earlier square and star](PHASE_JOIN.md), which a single degree count
could distinguish.

## Raising the dimension

Add D−1 pairs of opposite poles as in the previous construction. Each
pole joins every other vertex except its opposite. The graph coordinates
give the same three resolution ranges as before. In the middle range
a fitting group consists of a base clique and at most one pole per pair.
The permutation preserves the exact pole subset, even when we ask about
a particular base label. The count by size in both configurations is
encoded by (1 + 6x + 5x²)(1 + 2x)^(D−1).

[PhaseLocal.lean](PhaseLocal.lean) verifies the permutations.
[PhaseLocalHole.lean](PhaseLocalHole.lean) checks the square cycle joined
with the pole choices and rules out a filling. In the path system every
top-dimensional face uses a path edge and one pole from each pair.
For a proposed nonzero cycle, choose the least path label it uses.
Every face using that label must use its successor. Removing the
successor from one such face gives a boundary term with a unique
completion in the cycle. [PhasePath.lean](PhasePath.lean) formalises
the contradiction.

The matching depends on which label is marked. Joint membership of two
specified labels can distinguish the examples. For instance, 0 and 5
fit together in the square system but not the path at radius 1.
The theorem concerns single-label summaries, not a full labelled graph.

Run `sh atlas/check-phase-local.sh`, `sh atlas/check-phase-local-hole.sh`,
`sh atlas/check-phase-path.sh` and `sh atlas/check-tests.sh` from the root.
Independent tests enumerate groups and compute boundary ranks for D = 1–4.
