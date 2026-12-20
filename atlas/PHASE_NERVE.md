# Which switches can vary independently?

Fix the [shared drift and jitter model](PHASE_SPACING.md) with the same
central-report and error assumptions. Make each report a vertex. Join
a group into a simplex when all its pairwise distances are strictly below
twice the jitter bound. Include the empty face. This is the strict
Vietoris–Rips complex of the reports.

**A group is a face exactly when all binary assignments on that group
are possible.** In fact one shared drift suffices for all assignments.
Set the drift so the smallest report in the group reaches the switch
threshold with maximum positive jitter. Every other member is still
strictly below threshold with maximum negative jitter. Conversely, two
reports separated by at least twice the jitter cannot switch in reverse
order, so the group loses at least one assignment.

## From faces to bits

The number of feasible patterns on the entire bank equals the number of
faces. To see the bijection, sort the reports, choose the first positive
switch and record which later neighbours are positive. Those indices
including the first form a face. All later non-neighbours are forced
positive. The all-negative pattern corresponds to the empty face.

With M faces the exact extra record cost is the least k such that 2^k ≥ M.
This counts combinatorial faces. It is sensitive to how distances are
arranged among labelled vertices, even when histograms match.

## A seven-report example

Divide these coordinates by 100. Take r = 0.2, s = 0.3 and d = 0.045,
so a distance of exactly 0.09 is excluded.

* A = (0, 1, 5, 6, 7, 9, 12)
* B = (0, 1, 3, 6, 7, 8, 12)

Both have the same multiset of all 21 pairwise distances and the same
multiset of six adjacent gaps. Thus at every threshold they have the same
edge count and number of connected components. At this threshold both
graphs even have a vertex adjacent to every other vertex, making both
complexes cones.

| Group size | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | Faces | Bits |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A | 1 | 7 | 18 | 22 | 13 | 3 | 0 | 0 | 64 | 6 |
| B | 1 | 7 | 18 | 23 | 16 | 6 | 1 | 0 | 72 | 7 |

The difference starts at triples. The full labelled distance matrix
still determines the complex. The histogram discards which pairs share
vertices, and homotopy type alone also loses the distinction.

[Lean](PhaseNerve.lean) proves the general statements in `iffFace`,
`faceCount` and `bits`. [Exact tests](test_phase_nerve.py) check every
subset and binary pattern in both examples. Run `sh atlas/check-phase-nerve.sh`
and `python3 -B -m unittest atlas.test_phase_nerve`.
