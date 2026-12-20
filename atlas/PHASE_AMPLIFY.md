# An unbounded recording gap at identical distance histograms

For every integer m ≥ 2, two lists of 7m distinct first reports have the
same pairwise distance histogram. Under the same switch and noise model,
the exact additional storage costs are 5m+2 and 6m+1 bits. The gap is m−1.

| Reports | A | B | Difference |
| ---: | ---: | ---: | ---: |
| 14 | 12 bits | 13 bits | 1 bit |
| 70 | 52 bits | 61 bits | 9 bits |
| 700 | 502 bits | 601 bits | 99 bits |

## Construction

Start with the [seven-point example](PHASE_NERVE.md).

* A = (0, 1, 5, 6, 7, 9, 12)
* B = (0, 1, 3, 6, 7, 8, 12)

Replace each x by (x + j/(4m))/100 for j = 0,…,m−1. Each list is
strictly increasing. For any ordered pair of base points, the difference
between two expanded reports equals the scaled base difference plus an
offset difference. Every pair receives the same list of offset differences,
so the full signed-difference distributions agree. This also gives identical
edge counts at every distance threshold.

Use report error 0.2, shared drift bound 0.3 and jitter bound 0.0425.
The strict face threshold is 0.085. A base gap of at most 8 allows all
pairs between those groups. A gap of at least 9 allows none.

## Counting the records

Write T = 2^m. A group contributing to a face can supply any nonempty
subset of its m vertices, giving T−1 choices. Grouping by the earliest
contributing group gives the exact counts including the empty face.

* A has 3T⁵ − 2T⁴ faces.
* B has T⁶ + T⁴ − T³ faces.

The largest simultaneous groups contain 5m and 6m vertices respectively.
The [storage theorem](PHASE_SPACING.md) translates the face counts to
the bit costs above. Both complexes are cones at this threshold. The gap
comes from the arrangement of overlapping groups. A labelled distance
matrix retains this information, while a histogram loses it.

This is a family of finite examples. The reports are given to the
decoder, and their spacing shrinks with m. The bound counts only the
extra fixed-length record required for worst-case recovery.

[Lean](PhaseAmplify.lean) proves strict ordering, histogram equality,
the counts and the exact bit thresholds. [Tests](test_phase_amplify.py)
also compare adjacent gap histograms. Run `sh atlas/check-phase-amplify.sh`
and `python3 -B -m unittest atlas.test_phase_amplify`.
