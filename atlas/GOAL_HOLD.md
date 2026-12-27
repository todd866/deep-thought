# A fixed goal can conceal a clock

Suppose a reversible system turns an episode into a target and keeps
showing that target after the episode disappears from view. For example,
it sees two binary phases and adopts their relationship, agreement or
disagreement, as the outcome to reproduce. Here the selection rule is
fixed. The target value comes from the episode.

**The internal state must still distinguish both which episode occurred
and how many updates have elapsed since preparation.** This is true even
when the visible target never changes again. No timer needs to be
specified in the lower bound.

[What happens on the next step?](ERASE_AGE.md) At the minimum state
count, one reading beyond the required horizon from each preparation
determines the full reversible machine up to renaming its states.

## Exact finite resource law

Let f be any deterministic update of a finite set A of n visible labels.
Let r count the labels that have no predecessor under f. For each label
a, supply one initial internal state start(a). One fixed injective step P
and one fixed readout must reproduce a, f(a), …, f^H(a) from that start.
No outside instructions, varying clock input or resets occur during the
run. Other hidden states need not be valid starting preparations.

The exact minimum number of internal states is

    n + H r,      r = n − |image f|.

This counts states. Encoding that many possibilities in a binary register
requires the ceiling of the base-two logarithm in bits. It does not count
the wiring or imply an energy cost. A permutation needs n states for
any horizon. A chain walking toward a single fixed end leaves one label
without a predecessor and needs n+H. A one-step collapse onto the
same end needs n+H(n−1). Both can have the same eventual outcome.

### Where the clock comes from

Suppose two paths meet at ages i < j. Undo i steps. The younger
preparation is now the older path at age j−i. Its label therefore has
a predecessor. A preparation whose label has no predecessor cannot be
the younger member of such a collision. At equal ages injectivity
distinguishes the preparations.

Count all n states at age H and all r such preparations at each earlier
age. They are pairwise distinct. Moreover, restricted to these r starts,
the internal state determines elapsed age. If one device works for every
horizon, a single decoder works for all ages. It follows that no finite
device can do so for r > 0. Decodability from the full microstate does
not imply an accessible clock at the visible interface.

### A permutation attaining the bound

Keep one incoming edge for each attained label. Match the r unused
predecessors bijectively to the r omitted labels. From each unused
predecessor x insert H private states displaying f(x) through f^H(x),
then connect the last to its matched omitted label. When H = 0 connect
directly. Every state now has one incoming edge and one outgoing edge.
During a run from a designated start, even immediate entry into a
private chain cannot exhaust it before the horizon.

## From an episode to a goal

Give episodes X and stored goals G distinct visible labels. An episode
x becomes select(x) in one step. Every stored goal stays fixed. The
missing labels are precisely the episodes. Including starts already
holding goals, the minimum is

    |G| + (H+1)|X|.

For a particular goal y with k episodes leading to it, at least 1+kH
internal states display y. Count each such episode at ages 1 through
H and the already-held y preparation at age H. The bounds sum to the
minimum after adding the episode labels, so they are simultaneously sharp.

For two phase bits x and y, store g = x XOR y. If actuator polarity c
turns command a into outcome a XOR c, choose a = g XOR c. Switching
polarity reverses the command and preserves the outcome. Flipping one
phase changes the goal. Flipping both preserves it. This is a readout
test with a supplied actuator model, outside the autonomous update.

| Horizon | States showing agreement | States showing disagreement | Total including four episode starts |
|---:|---:|---:|---:|
| 1 | 3 | 3 | 10 |
| 10 | 21 | 21 | 46 |
| 100 | 201 | 201 | 406 |

At horizon 100, given agreement after a new episode, the hidden state
distinguishes two possible episodes at each of 100 ages. The extra
state covers the already-held preparation. There is no assumption
that any of those possibilities is equally likely.

## What this says about agency

[Goal sensitivity](GOAL_TAPE.md) allowed a supplied goal tape. Here one
relationship is computed and retained under an autonomous update. We
still chose what counts as an episode, the selection rule and how a
goal is used. A reversible deterministic implementation passes the
polarity test. Neither test establishes freedom to choose a different
future with the entire initial state unchanged.

This clock records iterations since preparation, not elapsed physical
duration. A [sweep clock](SWEEP_READER.md) shows why identifying elapsed
steps and making effective use of them are separate requirements.
Repeated arbitrary [external overwrites](OVERWRITE.md) have a different
cost because each introduces another independent choice.

[Lean](GoalHold.lean) proves the lower bound, optimal permutation,
finite and unbounded age decoders, acquisition specialisation, per-goal
injection and actuator identities. [Audit](check-goal-hold.sh).
[Construction](goal_hold.py) and [tests](test_goal_hold.py) check every
self-map on one through five labels for H = 0 through 3 and the phase
example through H = 100. No claim of priority.

[Changing the goal](GOAL_REVISE.md) gives the exact minimum for several
commands, including the Fibonacci cost of being able to flip or reset a
bit. An autonomous reversible machine can replay every such programme.
