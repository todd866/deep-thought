# A blank display can conceal any permutation

Prepare one of four symbols. A device must display zero on each
of the next four steps. Its internal update is a fixed permutation.
Give it the smallest possible number of states, sixteen.

| Input | Step 1 | Step 2 | Step 3 | Step 4 | Step 5 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 0 | 0 | 2 |
| 1 | 0 | 0 | 0 | 0 | 0 |
| 2 | 0 | 0 | 0 | 0 | 3 |
| 3 | 0 | 0 | 0 | 0 | 1 |

**At step five the four readings must all be different. Any of the
24 permutations can appear in that column.** The table shows one
design. Each row is a separate run of the same device. No clock input,
release command or new observation of the original input is supplied.

This connects three requirements. The device preserves distinctions
during apparent erasure. It keeps track of enough elapsed steps to end
the blank interval. The way it connects those hidden states determines
which computation appears when the distinctions return.

## Why the distinctions return together

In general, prepare any of n labels. Let H be the positive number of
steps for which the display must show a fixed symbol z. Count the full
internal configurations, including the visible register. The minimum
from [the holding theorem](GOAL_HOLD.md) is n + H(n−1).

Consider all n preparations at step H, together with the n−1 non-z
preparations at each earlier age from 0 through H−1. These states
are distinct. At equal ages the update is injective. At different
ages undo the younger age. A non-z preparation cannot coincide with
a state already showing z.

At the minimum these states exhaust the device. All non-z states
are the original non-z preparations. Each needs an incoming edge.
None can come from an age below H, since the next reading would be z.
The n states at age H must therefore supply all n−1 non-z destinations.
The one remaining destination displays z. This gives a permutation.

To realise a chosen permutation g, connect each preparation x to
the preparation g(x). When the destination is z, keep that edge.
On every other edge insert H private states displaying z. This is
a permutation on exactly n + H(n−1) states. Even a run that reaches
the z preparation in one step stays blank through step H+1. All
other runs reach their assigned non-z destination at that step.

The map g is the input-output table at one particular age. Repeating
the experiment without preparing the device again need not apply g
a second time. Each choice of g specifies a device. This construction
does not show how to change its program while it is running.

There is also a timing prediction. A cycle of g visiting p non-z
symbols takes p(H+1) steps to come round, plus one step if it also
visits z. Each edge into a non-z symbol takes H+1 steps and the edge
into z takes one. In the table, the cycle 0 → 2 → 3 → 1 → 0 takes
sixteen steps. An identity response instead gives a fixed point at
zero and three separate five-step cycles, despite the same first
four blank readings from every input. This period count follows
directly from the construction.

## One extra reading per preparation determines the whole machine

The stronger result applies to **any** deterministic rule f on a finite
alphabet. From preparation x, require the visible sequence x, f(x), …,
fᴴ(x). Call a label missing if no input maps to it under f. Let r be
the number of missing labels. The exact minimum is n + Hr. Assume
that minimum and record just one more reading b(x) for every x.

1. If b(x) is missing, put g(x) = b(x).
2. Otherwise put g(x) = f(x).

Then g is a permutation. Every missing label appears exactly once
in the extra column. These are precisely the errors relative to
continuing f for one more step. The other entries must equal fᴴ⁺¹(x).
Together these conditions and the permutation test are sufficient
for the extra column to be possible.

To see why, pack all preparations at age H and all missing
preparations at earlier ages as above. Follow one step from an age-H
state. An earlier missing preparation at positive age already has an
incoming edge in this packing. The only possible destinations are
therefore a missing preparation at age zero or another age-H state.
In the latter case, cancel H steps by injectivity. The original
preparation led straight to the preparation f(x) in one step.

Consequently, every device at the minimum consists of the edges
x → g(x) between preparations, with H private states inserted on
each edge ending at a missing label. Their readings are forced to
be f(x), …, fᴴ(x). This determines every state, update, preparation
and reading up to renaming internal states. In particular it fixes
the response at all later times.

For each attained label choose which one of its predecessors will
go directly to it. Match the remaining r sources with the r missing
labels. Counting these choices gives the number of inequivalent
machines, r! times the product of the nonzero predecessor counts.
The counting argument uses the classification proved in Lean.

## A single spare state breaks the conclusion

A binary reset through step two needs four states. With five states
take either of the following permutations. Only state 1 displays one.
Prepare the input at the correspondingly numbered state.

| Device | Cycles of the hidden update | Step 4 from inputs 0 and 1 |
| --- | --- | --- |
| A | (0) (1 2 3 4) | 0, 1 |
| B | (0 2 3 4 1) | 1, 0 |

Both show zero for all three steps from either input. Even the extra
column now fails to identify the device. A visible trace alone cannot
establish that the machine has minimum size. The Lean theorem
`one_spare` gives such a pair at every positive binary horizon.

[When a visible finish forces a hidden clock](RECORD_FIT.md)
gives the exact cost of each possible extra column, for any number
of spare states, and the cost of keeping age decodable on every run.

The model assumes discrete updates and an initial preparation. It
derives a constraint on when information becomes visible again.
It provides neither an origin for those updates nor a thermodynamic
cost for implementing them.

## Verification

[GoalHold.lean](GoalHold.lean) supplies the packing and the minimum.
[EraseAge.lean](EraseAge.lean) proves the return rule, reconstruction,
converse and reset results. The [reconstructor](erase_age.py) checks a
candidate extra column. The [tests](test_erase_age.py) enumerate small
hidden permutations directly, infer the forced displays, and compare
each implementation with the reconstructed machine state by state.

```sh
sh atlas/check-goal-hold.sh
sh atlas/check-erase-age.sh
python3 -B -m atlas.erase_age
sh atlas/check-tests.sh -p 'test_erase_age.py'
```
