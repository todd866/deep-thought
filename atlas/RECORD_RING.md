# Which memory does the network protect?

Put a cyclic m-state cell at every vertex of a connected finite graph.
Each interaction adds the same shift g modulo m to both ends of a link.
Every move has an inverse. A stable reading must survive every allowed
link and shift, and may be any function of the population.

* If the vertices can be given two colours with opposite colours on
  every link, the complete record is the sum on one colour minus the
  sum on the other, modulo m. It has m possible values.
* If no such colouring exists and m is odd, every stable reading is
  constant.
* If no such colouring exists and m is even, the complete record is
  the parity of the sum. It has two possible values.

Complete means every invariant reading factors through this record,
including nonlinear readings. This extends the [opposite shifts
model](RECORD_MIX.md). A choice of signs turns the same-shift rule
into opposite shifts exactly along links crossing the two colours.

## A controlled change

Close four cells into a square. Compare a fifth interaction on an
existing side with one across a diagonal. The diagonal creates a
triangle. Both experiments use five shifts and the same four cells.

| States per cell | Square and repeated side | Square and diagonal |
| ---: | ---: | ---: |
| 3 | 3 stable values | 1 |
| 4 | 4 | 2 |
| 5 | 5 | 1 |
| 6 | 6 | 2 |
| 8 | 8 | 2 |

The number one means there is no distinction left. The exact tests
also enumerate all 38 connected labelled simple graphs on four vertices
for m from 2 to 6.

## Where the factor two comes from

An invariant sees a change at one vertex as equivalent to the negative
change at its neighbour. Transport around an odd loop identifies a
change with its own negative. More generally, if any reading could
distinguish those signs at any vertex, that distinction would give a
consistent two-colouring by propagation along paths.

Once the signs coincide, opposite transfers are invisible too. So only
the total can matter, and changing it by twice any group element cannot
matter. The general answer for a non-bipartite graph with abelian
cell group G is the total modulo 2G. In a cyclic group, doubling reaches
everything for odd m and the even residues for even m.

## A single random pass and its cost

Visit all the links in a fixed order, with independent uniform shifts
hidden from the observer. Averaging over each shift makes every output
statistic invariant on that link. The averages commute. In one pass the
output laws agree exactly for initial states with the same complete
record. Lean also proves uniformity within a class given the complete
invariant. Fixed shifts alone do not erase information.

For a known initial configuration, if there are r equal-sized classes
the final class has mⁿ/r configurations. The classes above have equal
sizes because changing one coordinate cycles through all labels. With
equal configuration energies the marginal excess free energy above
uniform is therefore kBT ln r. For eight-state cells the diagonal
reduces this from three bits of excess to one. This last counting
interpretation uses the earlier [free-energy argument](RECORD_EXCHANGE.md).
It does not price the random controls or imply a release of heat.

This is a selection rule conditional on the local operation and the
available links. It does not derive which links form in nature or why
a physical system would implement those shifts.

[Lean](RecordRing.lean) · [Axiom check](check-record-ring.sh) · [Finite controls](test_record_ring.py)
