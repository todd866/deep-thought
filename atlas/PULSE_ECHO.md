# How long can a reversible switch look permanent?

Imagine being allowed to inspect any site of a memory, in its past or
future. You see both stored symbols exactly. You can choose each query
after seeing the previous replies. Could you ever certify that a switch
will stay on forever?

**In this family, every finite inspection of the permanent switch is
consistent with a periodic system that later switches off.** There is an
exact deadline if the possible finite sizes are bounded. The result uses
the same reversible update on every network. Only the far boundary changes.

## One bit of output, two possible histories

The [travelling pulse](PULSE_WAKE.md) starts at edge 0. Each edge stores
an older and a current symbol. Initially all current symbols are 0.
The older symbols are 1 except at the starting edge, where the older
symbol is 0. A reader looks at edges 0 and 1. Its light is on when both
edges alternate between two nonblank bits and their current bits differ.

On the infinite ray the light first comes on at state 6 and stays on.
On a finite path with edges numbered 0 through D, for D ≥ 2, it first
comes on at 6 and first goes out at **4D + 1**.

| Edges | First on | First off after onset | Full state period | Program steps per period |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 6 | 9 | 28 | 3 |
| 11 | 6 | 41 | 92 | 35 |
| 101 | 6 | 401 | 812 | 395 |

Suppose the possibilities are the ray or any finite path with 2 ≤ D ≤ M.
The light history through state H separates the ray from every finite
candidate **if and only if H ≥ 4M + 1**. This deadline concerns the fixed
light. An observer with a known size bound and arbitrary spatial queries
could simply look beyond the longest possible path.

## What an observer can know

At depth r < D the first discrepancy in the **complete pair** of
symbols occurs at positive time

    n = 4D + 3 − 2r.

The first discrepancy at the starting edge arrives two updates after
the discrepancy at its neighbour. The reader can go dark before the
starting edge itself shows any change from the infinite solution.

A stronger observer can ask for any finite depth at any finite age,
in either direction from the preparation. An absent site gives a
distinguishable reply. For each question, sufficiently long finite paths
give exactly the ray's answer. For past queries, exchanging the older
and current layers turns the inverse law into the forward law.

A policy chooses either a verdict or another query from the entire reply
history. Fix a run on the ray that ends with a positive verdict. By
induction on the length of that run, every sufficiently long path gives
the same replies, so the policy asks the same questions and delivers the
same verdict. Each of those paths later turns off. The policy need not
have an advance bound on its running time.

This rules out a sound positive certificate based solely on these
observations. A proof supplied with the global geometry can certify
permanence. A finite observation can also refute it by seeing the
light go out. No claim about arbitrary interventions, global queries
or statistical confidence follows.

## Why the source repeats

The proof allows branching, mergers and neighbours at the same level.
Assign every edge a level between 0 and D. Neighbours differ by at most
one level. Every edge above level 0 has a neighbour one level down, and
every edge below level D has one level up. Each edge has an endpoint.
Seed every level-zero edge. The initial current bits may vary arbitrarily.

A traversal takes T = 2D + 3 updates. At that instant the opposite
boundary is in exactly the starting configuration for a return pulse,
with only the departing boundary's bits toggled. A round trip toggles
both boundaries. Two round trips restore all bits. There is a blank
somewhere between launches, and the first two launches after the origin
differ from it in a boundary bit. Invertibility rules out a shorter
return in the second half of the cycle too. Thus the least period is
4T = 8D + 12 for D ≥ 1 and a nonempty starting boundary.

A reader at levels 0 and 1 is on for states 6 through 4D in one of the
two round trips and off throughout the other, for D ≥ 2. Agreement of
the initial bits selects the first round trip. Disagreement selects the
second. The example with D = 1 has no such lit interval.

## Which component remembers?

Let a lit reader apply a supplied reversible program step P. Count a step
when the update finishes, so the first possible completion is state 7.
After k full source periods the source is back at its start and the
program has advanced exactly k(4D − 5) steps. For the [tape
writer](EXCHANGE_ROTOR.md), that many cells have exchanged their two lanes.

This isolates three resources. The source supplies a repeating schedule.
The coupling specifies which update runs. A growing archive needs
storage beyond the repeating source. The combined map is invertible.
The reader drives the program without feedback. Swapping the source's
two layers reverses its motion but leaves the light unchanged. The choice
to advance P whenever the light is on comes from the coupling. Undoing
a program step requires reversing that coupling too. The model assigns
no heat cost and presupposes an ordering of updates.

## Verification

[Lean proofs](PulseEcho.lean) include `least_period`, `cycle_run`, `record`,
`first_difference`, `same_verdict`, `sharp_deadline` and
`no_finite_certificate`. The [finite checks](test_pulse_echo.py) use the
original exchange update. Run from the repository root.

```sh
sh atlas/check-pulse-echo.sh
sh atlas/check-tests.sh -p test_pulse_echo.py
```
