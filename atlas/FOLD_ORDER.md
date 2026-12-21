# The order forced by complete traversal

The [unnamed folds](FOLD_MEMORY.md) leave a static graph of possible
neighbouring snapshots. Can we recover a cyclic order without specifying
which direction a walk must take at each fork?

For example, take the graph

    0 — 1 — 2 — 3 ↺

The loop permits 3 next to itself. Each undirected link contributes both
ordered pairs. The loop contributes one. A state records one such pair.
A legal update takes (u,v) to (v,w) for some allowed neighbour w.

There are 64 deterministic rules, eight bijective rules, and exactly one
rule that can get from every state to every other. Its snapshot cycle is

    0 1 2 3 3 2 1   (repeat)

Every vertex except 0 has two possible exits. Six ordered pairs end
at those vertices, giving 2^6 rules. A bijection must match the two
arrivals to distinct departures at each fork, giving 2^3 choices.
[Independent enumeration](test_fold_order.py) checks odd sizes 3 to 15.

## General result

For the fold graph on N odd phases with N ≥ 3, a deterministic rule
on ordered pairs respecting overlap and reaching every pair from every
other pair exists and is unique. It is reversible. No assumption of
injectivity or preference for continuing forward is needed.

The proof uses the snapshot s(x) = {x,b−x} with 2b = 1 modulo N.
Index allowed pairs by e(x) = (s(x),s(x+1)). These are distinct and
already include both orientations since reversing e(x) gives e(b−x−1).
The coordinate x is only a proof device. The rule receives a pair.
Overlap permits the next index x+1 or b−x−1. If it chooses y = b−x−1
different from x+1, the inclusive cyclic interval from y through x
traps the trajectory. Reflection exchanges its endpoints and ordinary
steps stay inside until x, where the rule returns to y. The excluded
state x+1 proves failure of complete traversal.

Any finite controller covering all pairs needs at least N states.
With exactly N and full mutual reachability the pair map identifies
its entire dynamics with this rule. With extra memory, the cycle
0 1 0 1 2 2 1 covers all pairs of the five-pair graph but gives (0,1)
two different successors. Without reachability, immediate reversal
is a reversible rule on the pairs.

## What this supplies

The geometry and coverage requirements determine the relative order
of a minimal cyclic traversal. Reversing the pair and exchanging past
and future preserves the same rule. No absolute arrow or origin has
been selected. The model assumes adjacency, directed pairs, deterministic
succession and mutual reachability. It does not derive physical passage
of time or explain why every admissible pair should be visited.

[Lean proofs](FoldOrder.lean) apply to the snapshot pair graph directly.
Run `atlas/check-fold-order.sh` and `python3 -B -m unittest atlas.test_fold_order`.
