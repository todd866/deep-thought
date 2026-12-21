# Exact decisions with an inexact internal clock

In the [evidence stream](SELECTOR_STREAM.md), one reading of 011
contributes the pair of likelihood numerators (3,4). Two readings,
001 and 010, contribute (1,2) and (3,2). Componentwise multiplication
gives exactly the same pair. The common probability denominators differ
with length and cancel in the odds.

Keep the product of A numerators, the product of B numerators with zeros
replaced by one, and a separate count of those zeros. Every update can be
undone given its input. The register determines the optimal equal-prior
decision after every continuation. But the same register (3¹⁰⁰,4¹⁰⁰,0)
can occur at every age from 100 through 200. The register changes at
every step along any one path. The ambiguity is across different paths.

## How accurately can that register tell time?

For an unknown number of updates from zero through N, the best integer
decoder has worst-case absolute error exactly

    ceil(floor(N/2) / 2).

Count factors of two in the second product and add the third counter.
Call this number L. Each reading increases L by one or two. At age n
we have n ≤ L ≤ 2n. Take the integer midpoint rounded down between
ceil(L/2) and min(L,N). This reaches the bound. Conversely, use
floor(N/2) copies of 011 or replace each by the pair 001,010. The
same register has to serve both ages. This proves optimality, including
odd N. It is a worst-case guarantee. It gives no typical error estimate.

## What an exact clock costs

For any finite accumulator satisfying the [retention hypotheses](SELECTOR_RETENTION.md)
and decoding every age 0 through N, different ages must occupy disjoint
sets of states. Summing the triangular widths gives at least C(N+3,3)
states. This uses a reversible update for 000 and the ability to decide
after all continuations of length 2n at each cut n ≤ N. For N=200
the bound is 1,373,701 states. It concerns a clock built into memory.
An external timer, or a separate log, changes the question.

[Lean](SelectorAge.lean) checks the update, injectivity for a supplied
input, decisions, path collisions, minimax clock and finite capacity
bound. The natural-number update is injective, not onto arbitrary
register triples. It becomes a permutation on positive rational products
and an integer counter by division and subtraction on reversal.
That extension is a paper observation. No physical time scale is assumed.

[Tests](test_selector_age.py) enumerate reachable registers through
horizon 16, check all 101 example ages and invert individual updates.
Run atlas/check-selector-age.sh and python3 -B -m unittest atlas.test_selector_age.
