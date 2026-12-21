# A blocked passage stores a distinction

The [fold graph](FOLD_ORDER.md) has one state per ordered pair of
neighbouring snapshots, including the loop. Assume a deterministic
reversible successor respecting overlap. The successor is allowed
to reverse direction. No complete traversal is assumed.

## A local test

At each vertex with two possible neighbours, look for a consecutive
triple A,B,C with B at that vertex and A different from C. The loop
counts as its own neighbour. Seeing one such passage in either direction
at each fork is necessary and sufficient for all states to belong to
one cycle. Witnesses may come from different runs of the same device.
Absence of a passage in a short sample cannot certify a blocked fork.

There are two arrivals and two exits at a fork. Injectivity forces
either both through-passages or both reversals. In the earlier indexing
of pairs by x, let R(x) = b−x−1 reverse the pair. The legal successors
are x+1 and R(x). If all forks pass, the update is x+1. A reversal
where those choices differ traps a proper interval.

## What persists when a fork blocks

Each blocked fork admits a conserved binary label distinguishing the
two incident links. At the fork itself the current snapshot is identical
on both sides. Two consecutive snapshots suffice to read the label,
even if their order is lost. The reader can depend on the device.

More generally, every conserved label on these states factors through
the unordered pair. To see why, suppose its values at x and R(x)
differ. The rule must continue through x. Reversibility forces the
opposite passage too, propagating the inequality to x+1. Propagating
around the reference index forces the entire rule to be the full
cycle, contradicting the inequality. This uses the circular indexing
of possible states, with no reachability assumption on the actual
successor. Conversely, a conserved label depending on a single snapshot
must agree across every link and is therefore constant.

The bit records which invariant part was occupied initially. This
does not explain how to write or erase it. Different cuts can give
dependent bits. For example a walk alternating 0 and 1 can visit both
vertices indefinitely and miss the isolated self-loop at 1.

[Lean](FoldCuts.lean) proves the test and decoder. [Tests](test_fold_cuts.py)
enumerate 2,046 reversible rules on the paths with one through ten forks.
They also find one more cycle than blocked forks throughout this range.
That count is a finite check here. Run `atlas/check-fold-cuts.sh` and
`python3 -B -m unittest atlas.test_fold_cuts`.
