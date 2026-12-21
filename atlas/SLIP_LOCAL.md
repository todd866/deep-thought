# Sparse drive and dense communication

For 2n sites, n ≥ 4, [the two-source construction](SLIP_DRIVE.md) meets
a precision budget that a nearest-neighbour network cannot meet with
any number of nonnegative drives. Both use unit pinning. The lower
bound allows arbitrary drag, arbitrary positive drive strengths and
rewiring at each instant. The readout network and the ring used in the
drag functional have distinct roles.

## The witness

Pick any site o. Its displacement passes through −1/6 between the two
staggered endpoint plans. At that instant its absolute circular error
is 1/2. The instant can depend on o but is independent of the network.

Write h for absolute errors, P for symmetric nonnegative coupling with
zero diagonal and unit row sums, and f = 2h − Ph for the loads. Let d
count the positive weights in row o. Let S sum the negative parts of f
over those d neighbours only. Write ε = Σ h² − 1/4 at this instant.
Then [SlipLocal.price_at_every_site](SlipLocal.lean) gives

    max(0, 1/2 − S)² ≤ 4d ε.

Indeed, neighbour j receives at least P[j,o]/2. Summing the neighbour
balances gives 2 Σ_neighbours h + S ≥ 1/2. Apply Cauchy–Schwarz.
On an even cycle with equal neighbour weights, h equal to 1/2 at o,
r at its two neighbours and zero elsewhere gives equality for
0 ≤ r ≤ 1/8. This is a signed snapshot. Loads outside the neighbourhood
can also be negative.

With nonnegative loads ε ≥ 1/(16d). For d = 2 the total squared error
therefore reaches at least 9/32. The dense construction stays at or below

    1/4 + (2n−1)/(16n²).

Matching this requires d ≥ n²/(2n−1) > n/2 at each site's crossing.
For a fixed network this constrains every row. For a rewiring network
the rows may face their constraints at different times. At 100 sites
at least 26 neighbours are necessary, while the dense witness uses 99.
The minimum sufficient degree is open.

This separates simultaneous external control from connectivity within
an instantaneous linear equilibrium model. It gives no speed limit on
a dynamical local system with memory. A useful next test is to replace
the balance equation with a local update and quantify what delay or
stored state buys at the same precision.

Run atlas/check-slip-local.sh and python3 -B -m unittest atlas/test_slip_local.py.
