# Finite energy, infinite ambiguity and the cost of waiting

The [four-mode family](CLOCK_PRECISION.md) can hide a countable
product of circles at finite total squared amplitude. There is a
distinction between keeping a small sensor error at every event and
having one finite squared-error allowance across the entire history.

## One fixed system

Fix 0 < d < 1. In ring i = 0,1,… multiply all four initial modes by
aᵢ = 2⁻ⁱ. Each ring has an independent unit complex phase zᵢ. Its modes
start at

    aᵢ (zᵢ−1, (1−d)zᵢ, (1+d)zᵢ, zᵢ+1).

The clock modes are nonzero and unequal. Both decrease with i, so
this assumes an ideal phase detector that works at arbitrary amplitude.
The positive rate is 1 + aᵢ²(6+2d²). All phases give identical times
within each ring, although different rings run at different rates.
Events are counted locally. There is no global sequential event counter.

Total squared amplitude, our model energy, is conserved and equals
4(6+2d²)/3 by a geometric series. This does not count a cost for
maintaining the detectors or model the thermodynamic energy of a device.

## A spatial error budget

At every retained reading the phase-dependent part is at most 2d aᵢ
in magnitude. Keep the early rings fixed. From index N onward use the
common record obtained by dropping just that part. The sum over rings
of squared worst errors, each maximum taken over all sites and events,
is exactly

    B(N) = (16/3) d² 4⁻ᴺ.

It is an upper bound by the response formula and is attained at site 2
on every fourth event. For any positive budget choose N large enough.
The system parameters remain fixed. Every assignment of phases in
the tail fits that same record, even with exact timestamps. Counting
all three retained sensors separately in each ring at any one event
per ring costs at most 3B(N).

This hidden set has the topology of a countable product of circles
even in the squared-amplitude norm. Each phase is recovered continuously
from its first mode by dividing by its nonzero scale and adding one.
Conversely, the contribution beyond index L to squared distance between
two states is at most four times the energy of that tail, uniformly
tending to zero. On finite prefixes the encoding is continuous.
This is a paper argument. The hidden set also shrinks in diameter with
the budget. Infinitely many degrees of freedom do not imply a large
unresolved amount of energy.

## A temporal error budget

Take M readings of ring i at site 2 on events 0,4,…,4(M−1).
One record fits **every** unit phase under a total squared-error
allowance B on those readings if and only if

    M (2d aᵢ)² ≤ B.

The centre achieves the bound. Opposite phases force it, even if the
proposed record changes at every visit. For d = 1/4 and B = 1 the last
ambiguous visit count is 4, 16, 64, 256 for rings 0 through 3.
One more visit excludes the full circle. It need not identify the
phase exactly. The bound concerns this specific subsequence.

With infinitely many such visits, two distinct phases cannot both have
finite cumulative squared error against the same history. Each error
would tend to zero, yet their ideal readings remain a fixed distance
apart. In particular one finite global squared-error budget across
all readings forces uniqueness. Persistent bounded errors need not
satisfy this stronger hypothesis. No probability model is assumed.

[EnergyTail.lean](EnergyTail.lean) proves energy summability, active
clock modes, the scaled record and tail bound, recurrence, the sharp
finite-window threshold and infinite-history uniqueness per ring.
Run `sh atlas/check-energy-tail.sh` and
`sh atlas/check-tests.sh -p test_energy_tail.py`.
