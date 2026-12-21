# Every finite match is possible. The complete target is unreachable.

In the [boundary phase model](BOUNDARY_PHASE.md), a state is a sequence
of phases x₀, x₁, … in turns. Its record contains all comparisons
xᵢ − 2xᵢ₊₁ modulo one. Throughout this note a permitted motion is a
continuous path that keeps the entire record fixed at every instant.

Starting at any x, form a target by adding +1/3, −1/3, +1/3, … turns.
It has exactly the same record. Every finite selection of its coordinates
can be matched simultaneously by a permitted motion. No permitted path
reaches the whole target.

## A measurable obstruction

Lift the first phase along the path to real turns starting with zero
displacement. Let s be its net displacement at the end, including
complete turns. Matching the first d phases requires at least

    |s| = 2^(d−1) / 3 turns at the optimum.

| Matched phases | Least absolute net turns | Next phase error at minimum |
|---:|---:|---:|
| 1 | 1/3 | 180° |
| 4 | 8/3 | 180° |
| 10 | 512/3 | 180° |
| 20 | 524288/3 | 180° |

The next phase is exactly opposite whenever the prefix matches and
the rotation is below the minimum for one more match. The assertion
concerns this target and this constraint. It gives no universal claim
about forecasting unrelated trajectories. Turns measure displacement,
with no energy law, speed bound or physical clock assumed.

## Why it happens

The lifted phase displacements obey gᵢ = 2gᵢ₊₁. Their difference from
this equality is integer valued, continuous and initially zero. Hence
every permitted endpoint has coordinates xᵢ + s/2ⁱ. Conversely every
real s is realised by a straight interpolation in this parameter.

Matching coordinate n forces s/2ⁿ to be congruent to ±1/3. The shortest
choice s = (−2)ⁿ/3 matches every earlier coordinate as well. An exact
match at all indices would require an unbounded real endpoint. If the
next coordinate differs, doubling its error gives zero, forcing a half turn.

## The topology of the hidden states

For any compatible target, a slide can match any chosen finite prefix.
Consequently the accessible line is dense in the full set of states
with that record, in the product topology. This set is connected as the
closure of a continuous image of the real line. The example proves it is
not path connected. Every continuous observable into a Hausdorff space
that stays constant along all permitted paths from x is constant on the
whole compatible set. It cannot label which compatible states are reachable.

The zero-record equations define the dyadic solenoid, the inverse limit
of circle doublings. Other records give its translates. The Cantor result
from BoundaryPhase fixes the first phase too. Here that phase is allowed
to move during a path. The two conclusions concern different sets.

The quantifiers matter. Each finite test may use a different endpoint.
No single endpoint passes all the tests. An observer with a fixed bound
on net turns can already exclude the target using a sufficiently long
finite prefix. The model imposes no such bound across all experiments.

Run atlas/check-phase-travel.sh for the 14 public theorem audit and
python3 -B -m unittest atlas/test_phase_travel.py for rational examples
through 65 matched phases. No priority claim is made.
