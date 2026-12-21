# Exact precision threshold for a reversible local readout

Take N = 2n sites on a ring, D = N−1 and unit pinning. The dense
equilibrium map in [the two-source switch](SLIP_DRIVE.md) takes loads f
to absolute errors h. Summing the equations gives Σh = Σf. Substitution
gives the complete readout

    h_j = (D f_j + Σf)/(2D+1).

Consider a single snapshot with total load in [0,1]. Every site knows
N and starts with its own input. A tick uses itself and its two adjacent
sites. Require absolute error at most ε at every site for every allowed
input at a common deadline. No input-dependent prior advice is available.

## A jump in the minimum number of ticks

* For ε ≥ 1/(4N−2), zero ticks suffice. Replace Σf by 1/2.
* For 0 ≤ ε < 1/(4N−2), exactly N/2 ticks are necessary and sufficient.

For the lower bound compare zero load with one unit pulse. Their target
responses differ everywhere by at least 1/(2N−1). Below the threshold
every site must distinguish the two inputs. In t ticks a changed seed
can affect at most 2t+1 sites, regardless of local memory or computation.
This comparison already uses at most one active source. The bound is
for the input family, not every prescribed handoff. If total load is
known in advance, the displayed formula is local and immediate.

## Reversible implementation

Each site starts with its load in three registers and zero in a fourth.
Keep the home value, shift the two other copies in opposite directions
and accumulate one outgoing and one incoming value. After t ticks the
accumulator at j sums the cyclic interval [j−t,j+t). At n ticks each
input has appeared exactly once. Read the formula above. The inverse
tick undoes both shifts and subtracts the same increments. Another n
inverse ticks restore the initial registers, retaining the input.

[SlipRelay.lean](SlipRelay.lean) proves both inverse identities, locality,
the interval sum, exact reconstruction, the pulse bound, the midpoint
guarantee and reset. The switch theorem works for any bijection between
relay positions and switch sites, including alternating order. It
reproduces each absolute-error snapshot given its prescribed loads.
The local registers use exact real arithmetic. This is a distributed
calculation of the [dense map](SLIP_LOCAL.md), with different equations
from a passive nearest-neighbour equilibrium. No continuous trajectory,
autonomous load selection, physical clock or energy cost follows.

Run atlas/check-slip-relay.sh and python3 -B -m unittest atlas/test_slip_relay_time.py.
