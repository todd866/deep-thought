# How many bits can nine coordinates hide?

Fix 1,023 labels that initially need ten bits to identify an admissible
group. Each coordinate may move by at most the window radius d. In nine
coordinates the largest possible new budget lies **between 513 and 575
bits**, inclusive. In ten coordinates it can reach [1,023 bits](PHASE_CUBE.md).
These are worst-case fixed-length costs in the shared box model.

## A small set of points specifies the window

Let n be the number of labels, q the number of coordinates and w an
upper bound on the size of any group fitting a translated half-open box
of side 2d. Given any nonempty admissible group, choose a point attaining
the minimum in each coordinate. At most q different points are needed.
Their unordered set determines a box whose lower boundaries are those
minima. Every point in the group still fits because the original span in
each coordinate is strictly less than 2d.

For j chosen points there are at most C(n,j) choices. Once the box is
known, the j anchors are included and at most w−j other labels remain
optional. Infeasible anchor sets contribute nothing. For 1 ≤ q ≤ w,

    number of groups ≤ Σ (j = 0 to q) C(n,j) 2^(w−j).

This overcounts, including the allowance at j = 0. It works with ties.
The [previous width theorem](PhaseMinimum.lean) gives w = 512 because
singletons and the empty group exhaust the initial 1,024 codes.
[PhaseAnchor.lean](PhaseAnchor.lean) checks the count is bounded by a sum
strictly above 2^574 and at most 2^575. This improves the earlier
[811-bit upper bound](PHASE_MINIMUM.md). The sum need not be attainable.

## Two cubes reach 513 bits

Place all 512 corners of a nine-dimensional cube around the origin.
Add 511 corners of a second cube centred at 5d in each coordinate.
Both have side 2d. Initially only singletons and the empty group fit.
Move each corner inward by δ in each coordinate relative to its own
centre, with 0 < δ < d. Every subset within either cube now fits and
no group can span the gap. The first cube alone supplies 2^512 groups.
One singleton from the second forces another bit, and a cube selector
plus 512 membership bits always suffice.

[PhaseTwin.lean](PhaseTwin.lean) verifies the two budgets for arbitrarily
small shifts. The remaining gap of 62 bits concerns the maximum over
all allowed configurations. It is separate from measurement error.

Run `sh atlas/check-phase-anchor.sh`, `sh atlas/check-phase-twin.sh`
and `sh atlas/check-tests.sh` from the root.
