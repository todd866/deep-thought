# Exact fixed-sensor capacity on the reversible return wire

For N positive, read the first 2N detector bits in the
[return wire](SLIP_RETURN.md) model. Each rotor starts in one of four
phases, 2, 5, 9 or 12 modulo 14. The intervention, coupling, update
order, cleared wire and deadline are fixed. A fixed sensor at each site
may be any memoryless Boolean function of its full local phase.

| Rule | Log base two of the number of distinct records |
|---|---:|
| Fixed, height in {1,6} | N |
| Best fixed, height in {1,5,6} | N + floor(N/2) |
| [Alternating](SLIP_DUPLEX.md) | 2N |

[SlipCapacity.upper and attained](SlipCapacity.lean) give a matching
bound and witness. Even different fixed rules per site cannot improve
the middle row. For even N the advantage of alternating is one third
over the optimal fixed count in bits. The earlier factor of two compares
against the original fixed rule.

## Where the extra bits come from

Index sites from zero and detector readings from one. Compare readings
at odd tick t and tick t+1. The two paths see the same phases where
they overlap because of the staggered update. Their XOR is precisely
the initial sensor value at site t if t < N, and zero thereafter.
All N odd readings and only floor(N/2) even readings can be independent.

Adding height 5 to the original sensor exposes the initial height at
every odd site through those early differences. Conditional on all even
starting heights, the record then recovers all starting heights.
The first unequal branch reaches the detector without cancellation
since earlier phases agree and later sites present equal heights before
activation. The extra height test does not affect the first flash.

The theorem optimal gives a bijection onto the retained bits for *each*
choice of even starting heights. Thus each valid record is consistent
with exactly 2^ceil(N/2) preparations, one per even-height assignment.
The branches can depend on that assignment. The record alone need not
identify every branch. For uniformly sampled preparations the distinct
records are equiprobable, so the same bit count is Shannon entropy.

This is a finite observation bound for the specified wire. It excludes
extra local memory, updated sensing rules, and later readings. The
readout clock and the wire remain supplied resources.

Run atlas/check-slip-capacity.sh and python3 -B -m unittest atlas/test_slip_capacity.py.
The numerical checks count all preparation and record pairs for N = 1
through 6 and test the odd-tick difference formula.
