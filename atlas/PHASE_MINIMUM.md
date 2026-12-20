# How many coordinates does the full jump require?

For k ≥ 3, the minimum is exactly k in the [shared box model](PHASE_CUBE.md).
Start with any finite labelled configuration whose admissible groups can
be identified in k bits. Move each coordinate of each point by at most
the positive window radius d. If the new minimum fixed-length record is
2^k − 1 bits, the configuration has at least k coordinates.
The [omitted corner construction](PhaseLimit.lean) attains this in
k coordinates with arbitrarily small positive shifts.

For 1,023 labels starting within ten bits, **nine coordinates allow at
most 811 bits** after the move. Ten coordinates permit all 1,023 bits.
The later [anchor bound](PHASE_ANCHOR.md) tightens 811 to 575 and shows 513 is achievable.

## Why a count of subsets reveals a dimension bound

Write n for the number of labels. Exact saturation requires n = 2^k − 1.
Any fewer labels could be encoded using their membership bits. Any more
would already exceed the initial budget with just singletons and the
empty group. At saturation these exhaust the original budget, so no
original group contains a pair.

If the new configuration has q coordinates, each admissible group splits
into at most 2^q original groups by the [box partition](PhaseCube.lean).
It therefore has size at most 2^q. To convert this size bound into a
storage bound we must count *all* admissible groups, even small ones.

[PhaseDensity.lean](PhaseDensity.lean) proves a general counting inequality.
If every group omits at least r of n labels and group membership is
determined by pairwise compatibility, then the number M of groups satisfies

    M ≤ 2^n (3/4)^r.

A missing pair gives two branches. Omitting the first label leaves n−1
available labels. Including it forces omission of its partner and leaves
n−2 free labels. Each branch still has at least r−1 forced omissions
among its free labels. The fractions 1/2 and 1/4 sum to 3/4.
This argument allows forbidden singletons. The constant is sharp for
disjoint forbidden pairs. Half-open boxes qualify because each coordinate
can use its own minimum to choose the window.

Omitting at least three labels leaves at most 27/64 of all subsets.
That fits in n−1 bits. Hence an n-bit requirement needs some group
containing at least n−2 labels. For k ≥ 3 this exceeds 2^(k−1), so
q must be at least k. [PhaseMinimum.lean](PhaseMinimum.lean) checks
the implication and the 811-bit calculation for r = 1,023 − 512.

This infers a minimum number of box coordinates conditional on the model,
its movement bound and exact worst-case record costs. It does not infer
physical spacetime dimension or identify hidden coordinates from one trace.

Run `sh atlas/check-phase-density.sh`, `sh atlas/check-phase-minimum.sh`
and `sh atlas/check-tests.sh` from the repository root.
