# A consistent cyclic order without a preferred direction

Take a ring of m vertices (m ≥ 3) without a chosen direction. We
number the vertices for bookkeeping. At each vertex place a state. Two
neighbours must be related by a reversible map F in **either** direction.
The two neighbours of any vertex must have distinct states. No first
vertex or time interval is designated by either rule.

These static rules force a consistent traversal. Once an edge uses F
in one direction, the next edge cannot turn back since that would repeat
the previous state. The same holds for the inverse. Switching F and its
inverse leaves the admissible labellings unchanged.

For a specified state x on a marked vertex, suppose F²x ≠ x. Then a
labelling exists exactly when F^m x = x. If it exists, exactly two
labelled solutions have that anchor. They use opposite orientations.
Reflection exchanges them. Up to that reflection they are the same
unoriented pattern. A marking is used to compare solutions, not to
impose a physical initial state.

## Apply the test to the reversible counter

At the [counter](AUTONOMOUS_TICK.md) state (0,1), write P for the additive
order of the nonzero tick z. A ring carrying this state fits exactly
when P+1 divides m. With z = 9 modulo 15, the shortest compatible ring
has six vertices. Reading the phases from the marked state gives

    0   9   3  12   6   0
    0   0   6  12   3   9

The two adjacent zero readings correspond to distinct controller states.
The distinct-neighbours test concerns full states, not phase readings.
The constraint excludes the stationary one-state component. It does
not show why the active component is physically selected.

## What must be remembered?

Given the full current state, one orientation bit is necessary and
sufficient for a single deterministic reader to continue either labelled
solution. A fixed choice would need no extra storage if only one direction
were required. Remembering the previous neighbour can supply the bit.

If only phase zero is visible, there are two possible controller states
as well. The two following phase readings distinguish the possibilities.

| Controller bit | Direction | Next two phases |
| ---: | --- | --- |
| 1 | forward | z, 2z |
| 0 | forward | 0, z |
| 1 | reverse | 0, −z |
| 0 | reverse | −z, −2z |

For z nonzero and z ≠ −z, all four pairs are different. A reader
supporting both orientations and both zero positions therefore needs
at least four internal states at that reading. The controller bit and
orientation bit suffice for the whole trajectory. This is a worst-case
state count. It says nothing about an energy cost for writing the bits.

## Which assumptions matter?

Remove the distinct-neighbours condition and the labelling can fold
back. A four-vertex ring admits 36 labelled walks on a six-cycle if
backtracking is allowed and none if excluded. The tests enumerate both.
The ring already supplies one-dimensional adjacency, and the relation
uses an existing reversible map with its direction forgotten. The result
recovers coherent order up to reflection under these assumptions.
A preferred arrow, an elapsed duration and actual motion require more.

[UnorientedTick.lean](UnorientedTick.lean) represents the ring by periodic
coordinates on the natural numbers. The proof checks local propagation,
closure, both orientations, the counter period and the two memory bounds.
Run atlas/check-unoriented-tick.sh and python3 -B atlas/test_unoriented_tick.py.
Gemini drafted the ring enumeration and folding controls. The remaining
tests erase edge directions in explicit counter graphs and check the
phase-only predictions, including the exceptional case z = −z.
