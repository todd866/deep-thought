# A local trigger needs depth to coordinate a precise switch

Use the [participation theorem](SLIP_HELPERS.md) on 2n sites, n ≥ 2,
with 0 ≤ 3a < b. Consider any continuous switch at baseline drag with
summed squared endpoint error bounded by 1/4 + ε. Let

    c = (b − 3a)/(48b).

Lean proves that the path contains a half-turn snapshot with the following
property. Suppose a local computation produces its absolute circular
deviations in d rounds from a single changed site. Compare a run without
that change, with the same update rules and each site's same readout.
If the reference run has nonnegative outputs summing to L or less, L < c,
then the crossing site lies within d steps of the trigger and

    2d ε ≥ (c − L)².

The snapshot is selected before the trigger location, implementation
and background bound. With a silent background and ε ≤ C/n this forces
d ≥ n c²/(2C). This is a lower bound on dependency depth at an intermediate
configuration. The continuous path parameter need not count rounds.
No duration in seconds or dynamical equation is implied.

## What locality means

A site's state can have arbitrary internal memory. Whenever the two
runs agree at a site and its two neighbours, the next states there agree.
All initial differences are confined to one site. A site reads only its
own final state. A common external input can be included if the same
local agreement implication holds. Additional independent triggers or
a global readout can invalidate the bound.

After d rounds, differences are confined to the image of the integer
interval [−d,d] around the trigger. Wraparound only reduces the count.
Outside that set, total deviation is at most L. The half-turn must be
inside because L < c < 1/2. Remove that site. The remaining at most 2d
sites inside must supply at least c−L in absolute deviations with at most
ε in squared deviations. Cauchy–Schwarz gives the claim.

## Reversible signals can saturate the reach bound

Each site holds two unrestricted integers (x,y). Simultaneously update

    x'ᵢ = xᵢ₋₁ + xᵢ + xᵢ₊₁ + yᵢ
    y'ᵢ = xᵢ.

To reverse, recover every x from y', then subtract the three old x
values from x'. A single positive unit in an otherwise zero array gives
positive x exactly on the reachable set at every round. This uses
unbounded registers and does not conserve the oscillator drag.

For one specified snapshot, the minimum background sum is exactly the
deviation outside that set. The construction preloads a site-specific
gain equal to the desired deviation. Inside the set it releases that gain
on a positive pulse. Outside it always outputs its gain. This establishes
the converse for the permissive readout model. It does not generate the
gains, realise the full continuous trajectory, or establish that the
precision bound has optimal constants.

Run atlas/check-slip-signal.sh and python3 -B -m unittest atlas/test_slip_signal.py.
The tests check both inverse compositions on 6,561 four-site inputs,
propagation through wraparound and snapshots of the contracted construction.
