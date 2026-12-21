# How a global record survives a single pass of local exchanges

Start with 100 binary cells in any configuration. Choose any connected
network, for example a chain with 99 links. Visit the links once in any
fixed order. At each link toss an independent fair coin. On heads flip
both endpoint bits. On tails leave both alone.

The final configuration is exactly uniform among the 2⁹⁹ configurations
of the original parity. Even seeing any 99 cells reveals nothing about
the starting configuration. Seeing all 100 recovers its parity exactly.
Keeping the coin sequence allows every step to be reversed. One pass
counts edge operations and can take many sequential steps.

## What the local rule forces

For cells valued in a finite abelian group, add a group element at one
end of a link and subtract it at the other. Each fixed move is invertible.
On a connected graph every statistic invariant under every such move is
a function of the total. Transfers along a path cancel at internal
vertices. Using one root, any zero-sum difference can thus be assembled
from transfers between vertices and the root.

Averaging a future observable over a uniform transfer makes it invariant
along that link. Further link averages preserve this invariance because
the translations commute. After a connected list of links, the resulting
expectation depends only on the starting total. The uniform distribution
within each total class is unchanged by every translation, which fixes
the exact value of the expectation. This proves the one-pass result,
including repeated links, with no long-time limit.

## What is thermodynamically efficient

For any initial law P, let p be its distribution of totals. The final
law draws a total from p and is uniform conditional on that total. This
is the [collective ensemble](RECORD_EXCHANGE.md). Among **all** initial
laws with the same p, the result minimises free energy for equal cell
configuration energies and nonnegative thermal scale. The proof applies
the log-sum inequality separately in each total class. Excess free energy
above uniform equals kBT times the divergence of p from the uniform
single-symbol law.

Thus a definite binary total can survive with only kBT ln 2 of excess
free energy across the population. [Reuse](RECORD_REUSE.md) describes
how that relationship can subsequently control reversible operations.
This is a statement about the population marginal. It excludes preparation
of the random controls, their correlations with the population and the
cost of restoring them. It does not equate lost marginal free energy
with dissipated heat.

## Limits and controls

Conservation is built into the pair rule. A uniform initial population
remains uniform. The process cannot prefer one total over another. A
disconnected graph preserves separate component totals. Reusing one
coin on the chain of three initially zero bits produces only 000 and
101, leaving the middle bit fixed. Fresh independent uniform transfers
are sufficient. Connectivity alone does not imply mixing.

[Lean](RecordMix.lean) · [Checker](check-record-mix.sh) · [Exact tests](test_record_mix.py) · [Related phase construction](PHASE_ENSEMBLE.md)
