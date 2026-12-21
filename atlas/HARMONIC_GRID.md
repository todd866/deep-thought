# When an extra harmonic replaces a phase reading

[Lean proof](HarmonicGrid.lean) · [Earlier single-generator construction](GAP_ORBIT.md)

A single phase x lives on a circle of circumference one. A sensor reads
a list of integer harmonics h x modulo one, with 0 ≤ h ≤ H. We require
each pair of chosen inputs to differ by at least 1/q turn in at least
one output. This guarantees unique identification for errors strictly
below 1/(2q) per output. Negative orders give the same distances as
their absolute values. The model allows arbitrary choices of phase
points, and all the readings are simultaneous.

| Highest permitted order | Readings | Result at one-third-turn separation |
| ---: | --- | --- |
| 8 | Any three | 24 points impossible |
| 8 | 1, 2, 4, 8 | 24 points, optimal |
| 9 | 1, 3, 9 | 27 points, optimal |

Here optimal refers to the number of points for that order limit. With
order at most eight, four readings are necessary and sufficient for 24
points. Fewer than three could be padded by repeating a reading.

## Why simple counts miss the obstruction

Partitioning each output into three half-open arcs gives 27 boxes for
three readings. The input circle gives a different limit. An order-H
harmonic magnifies circular distance by at most H. Thus inputs must be
separated by at least 1/(qH), leaving room for at most qH points.
Both bounds permit 24 when H = 8 and q = 3.

At equality in the input bound, all points are forced onto one rotated
regular grid. Lean proves this by shifting the partition origin to any
chosen input. Every bin must be occupied, and the last bin can only
contain the point exactly one grid step behind the origin. Iterating
gives all offsets. This step rules out any rescue by uneven spacing.

For 24 points an offset k is separated by order h exactly when the
residue of hk modulo 24 lies between 8 and 16 inclusive. Offset 1 forces
order 8. That order sees none of offsets 3, 6, 9 and 12. Offset 6 needs
order 2 or 6, each of which misses all three others. The last order must
be odd to see offset 12. No odd order up to eight sees both 3 and 9.

Lean checks the exclusion on those five offsets for every ordered triple,
including repetitions and zeros. It checks the constructive examples
against every nonzero grid offset. The proof uses kernel reduction for
the finite cases. Run `atlas/check-harmonic-grid.sh` for the axiom audit.

The result concerns reliable phase configurations. Implementing a
particular timing program additionally requires suitable dynamics and
a detector. The three readings in the last row still share a single
generator. There is no general physical preference for the ninth harmonic
in this result.
