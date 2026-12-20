# Same group counts at every scale, different holes

For every positive dimension D there are two explicit point configurations
with the following properties in the [shared window model](PHASE_CUBE.md).

* At every radius d > 0 they have equal numbers of admissible groups of
  each size. One fixed size-preserving permutation of subsets works for
  all radii.
* For 1/2 < d ≤ 1 the first configuration has a D-dimensional cycle
  that cannot be filled. The second admits a filling of every cycle
  over the two-element field.

Consequently even the complete table of group counts by size and
resolution cannot decide whether a hole is present. The table discards
which groups share faces. The permutation of subsets does not preserve
inclusion. If the labels of admissible pairs were retained, the two
systems could already be distinguished.

## Five points give the first case

Start with a square plus an isolated point, or a four-spoke star.
Each has five vertices, four edges and no triangles. In the square
each vertex on the loop occurs twice in its boundary, so the boundary
vanishes modulo two. No triangle is available to fill the loop.
In the star, adjoining the hub to a face always gives a face.

To raise the dimension, set q = D−1 and add q pairs of poles. Connect
each pole to every vertex except its opposite and itself. Admissible
groups choose any clique in the five-point base and at most one pole
from each pair. The generating polynomial by group size is

    (1 + 5x + 4x²)(1 + 2x)^q.

In the first configuration take a square edge and one pole per pair.
The resulting simplices summed modulo two form a D-cycle. Each
boundary term cancels either in the square or in the pole choices.
There is no larger face, so no filling exists. The star hub still
provides a cone in the second configuration.

## Real coordinates and the Lean proof

[PhaseGraph.lean](PhaseGraph.lean) gives each vertex its own coordinate.
The point for a vertex has +1 in that coordinate, zero at neighbours
and −1 at other vertices. Up to radius 1/2 only the empty group and
singletons fit. Through radius 1 the fitting groups are precisely
cliques. Above 1 all groups fit.

[PhaseCensus.lean](PhaseCensus.lean) pairs the four square edges with
the four spokes by swapping subsets, preserving every pole choice.
[PhaseJoin.lean](PhaseJoin.lean) verifies the cycle, its degree and the
obstruction to filling. It constructs fillings in the second system
using the [mod-two cone identity](PhaseChain.lean).

The construction uses 2D+3 points in 2D+3 coordinates. D denotes the
dimension of the cycle, with no claim that the embedding is minimal
or that these are physical spacetime dimensions.

Run `sh atlas/check-phase-graph.sh`, `sh atlas/check-phase-census.sh`,
`sh atlas/check-phase-join.sh` and `sh atlas/check-tests.sh` from the root.
The Python tests compute faces from coordinates and check boundary
matrix ranks for D = 1 through 4.
