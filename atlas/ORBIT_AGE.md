# An internal clock that cannot be read continuously

In this model an exact infinite snapshot fixes how many moves have
occurred since a known origin. Every real-valued state function that
increases strictly on each permitted move is discontinuous at every
reachable state. This remains true when continuity is tested only
against other reachable states.

## The phase array

Start all coordinates at zero. Coordinate i has period 2i+3 and advances
by 1 for even i and 2 for odd i. Each move may also advance every
coordinate by one additional step. Both choices are reversible translations
when the input is known. All coordinates see the same binary drive.

After t moves, k of them with an extra step, the phase vector is

    X(t,k)[i] = ((1 + i mod 2)t + k) mod (2i+3).

The snapshot retains t and k. It generally forgets the order of the
choices. Theorems history and reachable identify exactly the allowed
snapshots with 0 ≤ k ≤ t.

## What can be read

For a known horizon H ≥ t, coordinates 2H and 2H+1 give t+k and 2t+k
without wraparound. Their difference is t. Their values also give k.
For example, before or at move 100, readings 73 and 123 at coordinates
200 and 201 identify move 50 with 23 extra steps.

Any two proposed finite ages fit under a common horizon. Consequently
the full snapshot identifies a unique pair even with no horizon supplied.
Theorem internal uses classical choice to define this inverse. It is
not a terminating algorithm on finite observations.

One stationary binary sensor can report the parity of k. Changes of that
bit recover the shared drive and hence every phase from the known origin.
Theorem exactRecord assumes an ordered reading after every move. It
does not derive the act of sampling or duration from the phase vector.

## Why even approximate clock design faces a limit

Pick any finite set of coordinates and let M be an odd common multiple
of their periods. Starting at X(t,k), take M ordinary moves or M enhanced
moves. Both resulting states agree with the original on those coordinates.
As the inspected sets exhaust the array, both sequences converge to the
original in the product topology. In that topology any finite selection of
phases can be inspected exactly and the rest are unconstrained.

A strictly rising real clock must be at least one full first increment
ahead on the ordinary branch. It cannot converge to its starting value.
This proves noSmoothClock, even for clocks with shrinking increments.

There is also an obstruction for every stationary binary sensor that
recovers complete histories. At a given positive age, adjacent k values
must have opposite labels. Otherwise swapping two consecutive moves
hides a difference forever. The two returning branches differ by M in
their counts, so they have opposite labels. Neither branch can be ruled
out from the original finite readings. Theorem nowhere shows that no
such sensor is continuous anywhere on the reachable set. This rules out
even an adaptive inspection of coordinates that always stops after
finitely many queries on a single snapshot.

## Scope

The construction assumes ordered updates, a known initial state and
exact access to ideal phases. It distinguishes an internally encoded age
from a physically accessible clock. It does not derive spacetime or
thermodynamic irreversibility. The [time-indexed reader](ORBIT_LATENCY.md)
uses a different resource, an external move number.

Run atlas/check-orbit-age.sh and python3 -B -m unittest atlas/test_orbit_age.py.
