# How dimension changes the cost of recording a group

Take 1,023 distinct points at the corners of a ten-dimensional cube
with one corner omitted. Let each side have length 2d. A translated
half-open box of side 2d can contain only one of these points at once.
Counting the empty group, there are 1,024 possible groups. Ten bits suffice.

Move every coordinate inward by the same arbitrarily small positive
amount δ < d. All the points now fit together. Every subset is a
possible group, so exact identification needs 1,023 bits.

## What the record specifies

Each label has q real coordinates. A group is admissible if some common
centre c puts every selected point in the window c + [−d,d)ᵠ.
Unselected points can also lie in the window. The record identifies
the selected subset, including the possibility of no selection.
It does not report the centre or reconstruct the coordinates.

[PhaseCube.lean](PhaseCube.lean) proves in `lineBudget` that for q = 1
this cost equals the [switch recovery budget](PHASE_SPACING.md) under
its central-region assumptions. Higher dimensions extend the geometry
of jointly variable groups. A separate physical model would be needed
to identify these group costs with a detector's actual output costs.

## Three bounds for a starting budget of k bits

* On a line the [sharp bound](PHASE_SHARP.md) is 2k − 1 for k ≥ 1
  in the drift model when each sorted report moves by at most d.
* In q coordinates the new group budget is at most 2^q times k if
  each coordinate moves by at most d. Split a new group according to
  which side of the new window centre each old coordinate occupied.
  This gives 2^q labelled slots. Each slot fits an old window, so
  concatenating its k-bit codes and taking the union recovers the group.
* In any dimension even an unrestricted move leaves a ceiling of 2^k − 1
  bits for a fixed label set. Every singleton and the empty group were
  admissible before the move. There can be at most 2^k − 1 labels and one
  membership bit per label suffices. [PhaseLimit.lean](PhaseLimit.lean)
  attains this ceiling in k coordinates by omitting one cube corner.

The factor 2^q for fixed q is asymptotically sharp. Give each corner
m ≥ 1 labels. [PhaseCorners.lean](PhaseCorners.lean) counts exactly
1 + 2^q(2^m − 1) groups initially and 2^(m 2^q) after contraction.
The bit costs are q + m and m 2^q. Their ratio tends to 2^q as m grows.
This example uses coincident labels when m > 1. The omitted-corner
example uses distinct points for 0 < δ < d.

The discontinuity depends on the hard window boundary. Neither example
asserts that an infinitesimal displacement supplies the additional bits.
The increase is in worst-case storage required if every admissible group
must be distinguished.

Run `sh atlas/check-phase-cube.sh`, `sh atlas/check-phase-corners.sh`,
`sh atlas/check-phase-limit.sh` and `sh atlas/check-tests.sh` from the root.
