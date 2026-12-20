# A hidden bit in every pulse

Choose a positive dimension D. A fixed collection of 2D+4 labelled
points can follow continuously differentiable, collision-free trajectories
that encode **any two-sided binary sequence**. At every real time,
every window radius and every group size, the count of fitting groups
through each labelled point is independent of the sequence.

The topology carries the sequence. At radius 3/4, halfway through
pulse n, there is a D-dimensional mod-two hole exactly when bit n
is false. This works for every integer n, including negative indices.
It gives 2^N possible strings of N pulses behind the same count history.

## Construction

Use the [square plus edge and path](PHASE_LOCAL.md) joined with D−1
pairs of poles. Select the square graph for false and the path for true
according to the bit at floor(t). With one coordinate per point, use
+1 for the point itself, 0 for a neighbour and −sin²(πt) otherwise.
At integer times the configurations coincide and all velocities vanish.
The self coordinate always separates distinct points by at least one.

At radius d the possible groups follow three regimes.

* For d ≤ 1/2 only the empty group and singletons fit.
* For 1/2 < d ≤ (1 + sin²(πt))/2 the groups are exactly graph cliques.
* Above that threshold every group fits.

The matching of groups can depend on the marked label and the current
bit. Each label's count as a function of time is identical across all
words. Following the identities of the other members of a group gives
a richer measurement that can distinguish the words.

## What Lean checks

[PhasePulse.lean](PhasePulse.lean) verifies the derivative of a gated
pulse at switches by bounding its difference quotient, and continuity
of the resulting velocity. [PhaseBreath.lean](PhaseBreath.lean) verifies
the three regimes. [PhaseWordFlow.lean](PhaseWordFlow.lean) checks
the count-preserving bijections, absence of collisions, shared resets
and the exact time-dependent hole criterion. Its shift is an invertible
map on words. Advancing the trajectories by one unit agrees with shifting
the word, and the full trajectories distinguish every pair of words.

The word is supplied as hidden state. This is a kinematic construction
with an external time coordinate. It does not derive a force law, an
energy budget or emergent time. In particular, the repeated positions
and velocities alone are insufficient as a deterministic state.

Run `sh atlas/check-phase-pulse.sh`, `sh atlas/check-phase-breath.sh`,
`sh atlas/check-phase-word-flow.sh` and `sh atlas/check-tests.sh` from
the repository root. The Python checks use coordinates and boundary
matrix ranks in dimensions 1 through 3.
