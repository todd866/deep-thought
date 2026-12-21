# What perfect timing leaves undetermined

Consider a finite state set X, reversible step F, and display C. A successful
start reads exactly 0, 1, …, N over the next N+1 observations, including
the current one. Let A be the set of starts and m its size. With uniform
sampling, [the sharp start bound](CLOCK_STARTS.md) is 1/(N+1).

**At equality every such clock admits exactly m! reversible update laws
that agree with the original away from display N. All of them give the
same display history from every initial state.** Each implements a distinct
permutation of the m starting states once per revolution.

For example, six states can form two three-cycles or one six-cycle.
In both cases a display repeating 0, 1, 2 can be identical at every tick.
In the first case the hidden bit stays fixed. In the second it toggles
on each return to zero. For m = 1 there is no hidden choice.

## Why the representation is forced

Map a start a and offset i in 0 through N to Fⁱ(a). The display recovers i.
Reversibility then recovers a. The resulting blocks cannot overlap. Write

    D = |X| − (N+1)m.

Exactly D states are uncovered. A successor of a block end that fails
to be a start must be uncovered. If it were inside a block at positive
offset, its unique predecessor would have a display below N. Distinct
ends have distinct successors, so at most D blocks can fail to restart.

At D = 0 this identifies every state uniquely with a start and a phase.
Each step advances the phase until the boundary. There the original
dynamics apply a permutation of A and restart at zero. Keep every interior
step fixed. The only remaining destinations available to a reversible law
are the starts, and every bijective assignment to them works. The display
therefore cannot identify the return permutation even with access to the
complete trace from every prepared state.

[ClockTower.lean](ClockTower.lean) checks disjointness, the deficit bound,
the exact decomposition, reversible replacement, trace equality for all
times, the factorial count, and completeness. Unlike the [ring
example](PROGRAM_CLOCK.md), no product structure is assumed.

The count compares alternative laws. A fixed clock has one return law.
This does not provide a physical mechanism to switch laws, establish
locality or energy costs, or derive time from an unordered system. The
proof assumes discrete updates and exact readings. The broader stationary
bound with tolerated error does not by itself give this decomposition.

Run atlas/check-clock-tower.sh and python3 -B atlas/test_clock_tower.py.
The tests enumerate 35,569 permutation/display pairs for one through five
states, N = 1 or 2 and readings in 0 through N, plus the six-state example.
