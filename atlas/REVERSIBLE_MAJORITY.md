# A reversible decision can remember order and lose the count

Take three votes. Begin at zero on a four-position dial. A yes advances
one position modulo four. A no exchanges positions 2 and 3, leaving
0 and 1 alone. Both moves are reversible and the rules never change.

| Votes | Positions visited | Final answer |
|---|---|---|
| Yes, yes, yes | 0 → 1 → 2 → 3 | Yes |
| Yes, yes, no | 0 → 1 → 2 → 3 | Yes |
| No, yes, yes | 0 → 0 → 1 → 2 | Yes |

The first two runs agree at every position despite different vote totals.
The last two have the same total but different final positions. The final
majority is correct for all eight input sequences. Knowing which move
occurred allows it to be undone. Merely seeing a transition may not
identify the move.

## What reversibility forces

Consider any deterministic single pass over N = 2m+1 binary inputs.
At a given stage a common continuation must preserve both equality and
inequality of states. Any sequence of input-controlled permutations has
this property. The theorem allows different rules at different stages.

After m steps, prefixes with different counts must have different states.
A common continuation could otherwise put them on opposite sides of the
decision threshold. Take m+1 representatives and append m+1 no votes
to each. They all lose and remain distinct by reversibility. Append m+1
yes votes instead. These states all win and also remain distinct.
Thus at least N+1 final states are necessary. Counting modulo N+1 suffices.

## What order independence adds

If the final internal state depends only on the total, distinct totals must
remain distinct even with unlimited capacity. Suppose counts i and j, i < j,
collide. Put the j−i differing votes first and give both runs a common
suffix containing i yes votes. Reverse that suffix. The initial block
of yes votes and the equally long block of no votes must now occupy the
same state. A new common suffix can make their majorities disagree.

At exactly N+1 states the converse holds by counting. Preserving every
total leaves exactly one state for each, so no final distinction can
depend on the order. This locates the extra assumption behind
[additive alignment](PHASE_MAJORITY.md). Equal capacity and identical
decisions allow different kinds of internal memory.

[Lean](ReversibleMajority.lean) verifies the bound, equivalence and fixed
four-position example. [Tests](test_reversible_majority.py) exercise the
fixed rule through nine votes. In a separate exhaustive family with three
stage-dependent yes permutations, no acting as identity and four states,
288 of 13,824 machines admit an exact majority reader. Exactly 72 of
those retain the count, precisely the 72 with order-independent final states.

Run `sh atlas/check-reversible-majority.sh` and
`sh atlas/check-tests.sh -p test_reversible_majority.py`.
