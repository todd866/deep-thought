# Two coupled phases protect five states where separate updates protect four

Use the [phase clearance model](PHASE_CLEARANCE.md) with circumference
50 per coordinate, maximum wrapped distance, error radius 8 (57.6°)
after every update, and distortion limit 18 for both the feedback map
and its inverse. Each state must stay within its own nonempty compact
region for every allowed error. A single autonomous map serves all states.

| Feedback on two circles | Exact maximum |
|---|---:|
| Each output depends only on its own input coordinate | 4 |
| Each output can depend on both coordinates | 5 |

Both cases permit arbitrary joint memory regions and a joint decoder.
At this tolerance the circumference divided by the required spacing
is 425/152, between two and three. The earlier integral-ratio result
therefore leaves room for coupling to help.

## The five-state map

Place centers at (0,0), (10,20), (20,40), (30,10), (40,30). Every
pair has wrapped maximum distance 20. The closed squares of radius 9
are the protected regions. The open squares of radius 10 have disjoint
interiors. In each such patch take the shortest displacement x from its
center, t = ‖x‖∞. Keep the direction and replace its radius by

    h(t) = max(t/9, 9t−80).

Fix the centers and the exterior. At radius 10 the map is the identity.
The inverse uses min(9t,(t+80)/9). Within each protected square the
output is at most one unit from the center. Even an eight-unit error
leaves it inside. In the outer band the correction varies with the larger
of the two displacements. This is where the coordinates interact.

Within one patch, differences in each coordinate are at most 20, below
the half-period of 25, so ordinary maximum-norm distance agrees with
wrapped distance. The local map and inverse are 18-Lipschitz. The
motion of either is at most eight times the distance to the patch
boundary. For points in different patches, each motion is at most
eight times the original separation. Adding the two motions to that
separation gives a factor of at most 17. The same argument applies to
the inverse since each patch maps onto itself. Exterior points have
zero motion. These facts give a global bijection with the required bounds.

## Why a sixth symbol cannot fit

The [spacing theorem](PhaseClearance.lean) requires deepest points
separated by at least 304/17, greater than 50/3. Sort six horizontal
positions around the circle. The three arcs from rank 1 to 3, 3 to 5
and 5 back to 1 cover one turn. One has length at most 50/3 and
contains at least three positions counting multiplicity. Among the
three corresponding vertical positions two are at most 50/3 apart.
That pair is too close on both axes.

## Why separate updates cannot protect five

On a single circle, among the next images of any three positions two
are at most 50/3 apart. Errors can move them toward each other by up
to eight each, leaving at most 2/3. After another update the separation
is at most 18 × 2/3 = 12. A second pair of errors can bring them to
the very same position. This uses separate possible histories for the
different initial symbols, as permitted by worst-case protection.

Choose one representative per symbol minimising the sum of the counts
of distinct positions on the two axes. If one axis has three or more
positions, merge two as above. Give identical positions identical errors
and let the other axis evolve with zero error. The number of distinct
positions strictly decreases on one axis and cannot increase on the
other. Every representative is still in its own region, contradicting
minimality. Hence at most two positions occur on each axis and at most
four symbols fit. Four are achievable by taking two centers 25 apart
on each circle and using the one-dimensional version of the same patch
map separately on each axis.

The minimisation works in any finite dimension by summing the counts
over all axes. Separate updates therefore protect at most 2^d symbols.
Repeating the coupled construction on m disjoint pairs protects 5^m
symbols in 2m dimensions at unchanged maximum error and distortion.
This is a lower bound for coupled systems in higher dimensions.

## Verification scope

[FivePhase.lean](FivePhase.lean) checks the local radial estimates, the
finite geometry and the two-axis minimisation argument.
[TorusPatch.lean](TorusPatch.lean) proves the result on the wrapped torus,
using these estimates and [PhaseClearance.lean](PhaseClearance.lean).

* `globalDist` and `bijection` establish the two-sided distance bounds and
  invertibility, including where adjacent patches touch.
* `lower` constructs five protected balls. `upper` rules out six arbitrary
  disjoint compact guards. Any larger family would contain six.
* `independentWitness` and `independentLimit` give the exact four-state
  comparison under the same model. Separate feedback means that each
  output coordinate depends only on that same input coordinate.
* `gridGuard` and `independentPower` give attainment and the independent
  upper bound in arbitrary finite dimension. `population` constructs
  5^m states in 2m dimensions. It pairs the centre coordinates, then
  applies one radial map using the maximum across the entire vector.
  This is a second implementation of the count obtained by repeating
  the two-phase controller on disjoint pairs. No optimality is claimed
  for coupled systems beyond two dimensions.

Run `sh atlas/check-torus-patch.sh` for the 35 assembly theorem audits.
The checker concatenates the two prerequisite sources and the new
module in dependency order. Run `sh atlas/check-five-phase.sh` and
`sh atlas/check-phase-clearance.sh` for their own theorem inventories.
The independent rational check `python3 -B atlas/check_five_phase.py`
exercises 2,660 points and 10,640 neighbouring pairs.
