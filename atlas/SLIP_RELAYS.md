# The spatial cost of a shared phase

Take N = 3m+2 rotors on a line, numbered from zero, with a controller
at site zero. A forward update at site i can read only sites at distance
at most one. Require one time-independent rule to reproduce the
[scheduled sweep](SLIP_FRONT.md) on all prepared inputs.

**Exactly m additional locations are needed for timing information.**
One toggling bit per location suffices. The location count excludes the
boundary controller. It counts physical copies, even if their contents
are perfectly correlated.

## Why arbitrary memory at the boundary cannot substitute

[SlipRelays.necessary](SlipRelays.lean) allows arbitrary auxiliary values
and even arbitrary dependence of those values on preparation and time.
Consider the state after one update. Restore only rotor zero and the
result is a valid initial preparation. All rotors from site one onward
agree between these two snapshots. Their required moves differ everywhere
because the schedule alternates. Every output at distance greater than
one from zero therefore needs access to an auxiliary location already
for the first two updates. In particular the neighbourhoods of sites
3, 6, ..., 3m are disjoint (packing). Their memories cannot be shared
under this radius limit.

## A reversible construction

A counter modulo 2N at zero supplies the initial pulse and the alternating
phase to sites zero and one. Put independently toggling bits at 3, 6,
..., 3m. Each controls a triple. Each moving rotor uses its own group's
phase and reads the old height immediately to its left. All control
registers start at zero. Theorem reproduction proves equality of rotor
states for the full 2N-update window for arbitrary initial phases.
Afterwards the counter repeats the pulse.

Even a mismatched set of phases gives a permutation. Given the updated
registers, undo their increments. Recover rotor zero, then subtract each
successive kick using the recovered left input. The forward radius is
one (radius_one). The proof of invertibility does not require an inverse
of radius one. Incorrect initial phases can change the trajectory.

Synchrony is supplied at preparation and updates are simultaneous. The
construction prices the distribution of an existing phase. It does not
explain the origin of synchrony, establish an energy cost, or show that
the boundary counter is minimal. The bound assumes fixed memory locations,
the original rotor alphabet and access to every prepared input.

Run atlas/check-slip-relays.sh and python3 -B -m unittest atlas/test_slip_relays.py.
