# What can the interval between events carry?

A finite reversible system can have the same entire sequence of event
states under every command sequence, yet reveal every command to an
observer with a second clock. Unlike the [snapshot example](RELAY_RESERVE.md),
comparing successive event states alone cannot recover the missing data.

## Setup

Let S be a finite nonempty state space, E a nonempty set of registration
states, and k ≥ 1 the number of commands. At each registration choose one
permutation and hold it until the first positive return to E. Count the
microsteps in that excursion as its duration. Each chosen update is
invertible. No autonomous mechanism generating the commands is assumed.
The Lean structure takes the first return and its minimality as data.
They exist on finite permutation cycles because each start recurs.

## Two sharp bounds

| Data available to recover each command | Maximum fraction of states in E |
| --- | --- |
| Starting registration and duration | 2/(k+1) |
| Duration alone | 1/k |

For a fixed command the excursions, excluding their final states, are
disjoint. An overlap would give an earlier return by running backwards.
Their lengths therefore sum to at most |S|, a finite form of the Kac
return-time bound. The induced return map is itself a permutation.

If m(x) different lengths occur at x across the k commands, their sum
with multiplicity is at least k + m(x)(m(x)−1)/2. Consequently

    Σ over x in E of m(x)(m(x)−1) ≤ 2k (|S| − |E|).

Full decoding given x requires m(x) = k everywhere. For duration alone,
some command must take at least k steps everywhere, since the k−1
shorter durations can name at most k−1 commands. Apply the excursion
bound to that command.

## A clock that hides its own internal timing

Take two events A and B and k−1 hidden states. For command c from 1 to k
arrange the same states in one directed cycle, with c−1 hidden states
between A and B and the remainder between B and A. Every event trace
starting at A is A,B,A,B,… . The successive durations for a held command
are c and k+1−c. Even the total duration of a round trip is independent
of that command. A reference resolving the intermediate event can read
it exactly. The first bound is attained.

For the second bound, use one event and k−1 other states. Put the event
on a cycle of length c and fix unused states. The duration equals c.

[Lean](ReturnBudget.lean) proves both upper bounds, the partial bound,
return bijectivity and a binary equality example with fixed event states.
The general witnesses above are paper constructions checked for k = 1…64
in [Python](test_return_budget.py). No novelty claim is made.

This counts states, not elapsed laboratory time or spatial dimensions.
A clock counting only completed events has no access to the microstep
count. A physical theory of emergent time would have to derive an
observable comparison from interactions within the system.

Run `atlas/check-return-budget.sh` and
`python3 -B -m unittest atlas/test_return_budget.py`.
