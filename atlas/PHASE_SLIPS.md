# Changing histories requires infinitely many full phase mismatches

The [clock paths theorem](CLOCK_PATHS.md) describes motions that preserve
all the links qⱼ = qⱼ₊₁⁴. Now allow a path to leave that constrained space.
Every phase stays on its unit circle and moves continuously. Write the
link mismatch as qⱼ / qⱼ₊₁⁴. It is 1 at alignment and −1 at a half turn,
the largest possible chord error.

## A necessary excursion

For endpoints on different clock orbits, **every** such path reaches −1
on infinitely many distinct links. The times may coincide. In particular,
accumulating small errors over infinitely many links can never suffice
if every link avoids the half turn.

[PhaseSlips.lean](PhaseSlips.lean) proves this in `unavoidable`. Lift each
phase relative to its starting value to a continuous real angle starting
at zero. The difference between one angle and four times the next ends
at a multiple of 2π. A nonzero multiple requires crossing π or −π.
If all links after some cutoff avoided that crossing, the final lifted
angles in the tail would follow a single clock. The exact endpoint links
would propagate that same clock back through every earlier mode.

## A route that hides every broken link from a finite prefix

Choose a cutoff N. For each j choose a clock shift aligning the endpoints
through mode max(N,j). Use the same initial shift for all modes. Then
apply each successive shift correction only to the corresponding tail.
Each stage begins and ends with all links aligned. Its interior can
disturb only the link at the boundary of that tail.

* `active` and `serial` keep every link j < N aligned and at most one
  link disturbed at any instant. The individual phases can still move.
* `weighted` bounds every chord error weighted by 2⁻ʲ by 2·2⁻ᴺ. This can
  be made arbitrarily small even though some unweighted errors reach 2.
* `late` proves that for different orbits, every final interval of this
  route contains a full mismatch. Each fixed link nevertheless settles
  before the endpoint.

The route is continuous in the product topology. Its correction intervals
shrink geometrically. It does not supply a finite speed or energy bound,
or solve a physical equation of motion. The weighted error is a measure
of link violations, not the error in an arbitrary sensor or the distance
travelled by the phases. A fixed finite prefix can miss the violations
even when the underlying motion is large.

Run `sh atlas/check-phase-slips.sh` and `sh atlas/check-tests.sh -p test_phase_slips.py`.
Rational controls compare serial and simultaneous half turns on the route
from zero phase to a third turn, including a late event at link 120.
