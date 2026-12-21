# Clock disagreements accumulate across a reversible chain

Consider two configurations that differ only at site zero. Their timers
are identical. Count updates until site D can first distinguish them,
choosing the common downstream phases to make this as early as possible.
Start when site 1 is scheduled to move. Let F be the number of changes
of timing phase between the groups of sites 1 through D.

| Earliest possible arrival | Forward | Inverse |
|---|---:|---:|
| General | D + F | D − F |
| No disagreements | D | D |
| Alternating triples, D = 3m+1 | 4m+1 | 2m+1 |

These are exact extremal times. The initial downstream phases can
differ between the two optimisations. A generic disturbance may arrive
later or never become visible. The reverse experiment varies an endpoint
state and applies the inverse map. It does not rewind the forward pair.

## Proof and scope

[SlipTransit](SlipTransit.lean) models the phase recurrence site by site.
Trajectory index i denotes physical site i+1. The function f counts phase
changes through that site. It starts at zero and increases by zero or one
per edge. A site moves on updates t with t ≡ i+f(i) modulo two.
Forward dynamics add seven or one according to the old left neighbour.
Inverse dynamics subtract the same kick using the already restored left
neighbour. Both use phase modulo 14 and the original height test.

Equal group phases give alternating moves at adjacent sites. A phase
change makes them move together. This costs one extra update forward
because the right site sees the old left input. In reverse those two
sites can transmit a difference in the same update. A newly changed
phase is held for the following update, so the difference can survive
the wait.

The theorem earliest excludes earlier dependence for every common
downstream preparation. The theorem attained constructs a witness.
The new site's starting phase shifts its whole driven trajectory by a
constant. Tune one copy to phase 2 at arrival and the other lands six
positions away, outside the neutral heights. The next site can then detect
the difference. This induction works at every finite distance.

The Lean theorem takes the two source paths as inputs, with opposite
neutrality at the first sampled source value for attainment. It does
not formalise a refinement of the entire [timer machine](SLIP_RELAYS.md).
The Python tests check that connection separately. They initialise the
boundary counter at 1 forward and 2 in reverse, toggling the reverse
bits once in advance, so both first updates use the same moving sites.
The source starts at 2 versus 0 and holds during that first update.
The counter's later pulses are allowed. Tests cover every timer pattern
through six triples and a 302-rotor chain with 100 phase changes.

The ratio approaches two in the alternating example. This concerns
dependency distances in a discrete permutation. It supplies neither a
thermodynamic arrow nor a physical speed limit. The elementary updates
used to implement the inverse may have different costs.

Run atlas/check-slip-transit.sh and python3 -B -m unittest atlas/test_slip_transit.py.
