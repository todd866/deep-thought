# Which phase can a configuration remember?

A reversible excursion may return to its starting configuration with a
nonzero net change. That discrepancy determines exactly what an observer
of the endpoint can recover. This is a path-independence calculation using
standard group and covering-space ideas.

## Start without a tick counter

Fix a reference configuration o. Allow a relation R(x,y,a) saying some
excursion from x to y has signed change a in an abelian group C. Staying
put permits zero, reversing negates the change, and concatenating adds
changes. Work in the component reachable from o. No trajectory, elapsed
duration, step size or preferred direction is selected.

The phase labels are an input. They could come from oriented comparisons
or from counting signed crossings. Counting crossings in both directions
as positive would violate the reversal assumption for integer counts.
The construction supplies neither an arrow nor a mechanism for making
an irreversible record.

## A complete test

Let H be all changes on returns to o. This is a subgroup. Pick any
reference excursion to x, of change s(x). Then

    possible changes on arrival at x = s(x) + H.

Subtracting the reference excursion closes any arrival into a loop.
Conversely, prepend any loop to the reference excursion. Consequently

* Exact phase is readable from the endpoint precisely when H is trivial.
* The coset modulo H is always readable. Any recoverable function of
  phase must be constant within each reachable coset.
* If both endpoint and phase must be recoverable, exactly |X| × |H|
  joint states suffice and are necessary in the finite case. Given the
  endpoint already, the extra register needs |H| values.
* A single nonzero integer return makes an exact unbounded counter
  impossible in finite memory, even if queried only at the reference.

The matching implementation stores x and h = a − s(x). An excursion
from x to y of change b translates h by s(x) + b − s(y). This update is
bijective between the two fibres. The input must identify the excursion's
change. An endpoint-only instrument cannot reconstruct missing history
after the fact.

## A three-configuration example

Arrange three configurations in a ring, with +1 clockwise and −1
counterclockwise. Net phase is measured modulo 12. One lap adds 3.
At the reference the possible phases are 0, 3, 6 and 9. The endpoint
remembers phase modulo 3. Four additional register values suffice to
recover phase modulo 12. Removing one link makes every return sum zero.
Changing the modulus to 5 makes all five phases possible at every vertex.

For a connected graph modulo L, choose spanning-tree potentials s.
Each edge x to y contributes the loop sum s(x) + b − s(y). These generate
H because the potentials telescope on a closed walk. Hence |H| is L
divided by the gcd of L and all fundamental cycle sums. This graph
calculation is a paper corollary. Gemini drafted an independent breadth-first
check of all 4,889 labellings of the complete four-vertex graph for L from
2 through 4, plus tree and triangle controls.

## Relation to earlier results

[Clockless](CLOCKLESS.md) asks whether a static structure selects a time
direction. [Clock scan](../bridges/CLOCK_SCAN.md) counts states once a
schedule exists. The result here locates the memory requirement between
them. It depends on what changes are possible on return, without an
external schedule. The noncommuting excursions in [Meta loop](META_LOOP.md)
also carry order information that an additive phase cannot capture.

[Lean](ReturnPhase.lean) proves the coset identity, readout criteria,
quotient readout, state bound, reversible update and integer obstruction.
The equivalence split supplies the matching state space.
Run atlas/check-return-phase.sh and python3 -B atlas/test_return_phase.py.
