# A memory invisible to ordinary readings

Take two banks of m labelled sites, with m ≥ 2. Each left site has one
partner on the right and each right site has one partner on the left.
The wiring is a permutation p. A command exchanges the partners of two
left sites. Assume the wiring persists between commands.

The [reader](MOMENT_REPAIR.md) averages half the difference across each
edge. For fixed site readings a and b, the answer is always

    (sum a − sum b) / (2m).

Every partner appears once. Even changing the readings at each step
cannot distinguish any two histories given the same readings at each step.
Every one of the m! wirings can be reached from any initial wiring by
reversible swaps. Thus the ordinary output is compatible with m! writable
states. This says nothing about reconstructing the commands themselves.

## A three-site experiment

Start with partners ABC. Swap rows 1 and 2, then 2 and 3, to obtain BCA.
Reverse the command order to obtain CAB. Give the left sites zero and
the right sites A, B, C readings 0, 1, 2. Both histories read −1/2
throughout. Now temporarily omit row 1 and average the two remaining
edges. BCA reads −1/2 and CAB reads −1/4. The same probe reveals which
order occurred. Undoing each history in reverse restores ABC.

## What a probe can recover

For a fixed known pair of reading vectors, omitting row r yields

    (sum a − sum b − a[r] + b[p[r]]) / (2(m−1)).

With distinct right-hand labels, a fixed set of single-row probes separates
all wirings exactly when it leaves at most one row untested. Two untested
rows could exchange partners invisibly. One remaining partner is forced.

With all single-row probes and worst-case absolute error ε per reading,
unambiguous recovery is possible exactly when every pair of distinct
right-hand labels differs by more than 4(m−1)ε. Lean proves the equivalent
separation of ideal probe vectors by more than 2ε in at least one coordinate.
At equality the midpoint is consistent with both wirings. The sharp example
exchanges just the two closest labels. For equally spaced labels spanning
[0,1], substitution gives ε < 1/(4(m−1)²). Fixed dynamic range therefore
makes this particular memory harder to read as it grows.

[MomentMemory.lean](MomentMemory.lean) formalises command composition,
reversibility, reachability, ordinary invariance, order sensitivity and
the two resolution criteria. Run `sh atlas/check-moment-memory.sh`.

The model assumes controllable swaps, retained connections, known test
signals and a reader that can omit one site without changing the wiring.
It demonstrates order-dependent memory. Whether coupled oscillators can
generate and retain these switches autonomously remains open.
